"""Confirm that a provable, weakened target fails the interval-game comparison."""
# SPDX-License-Identifier: Apache-2.0
import os
from pathlib import Path
import subprocess
import tempfile

LEAN = Path(__file__).resolve().parents[1] / "lean"


def replace_once(text, before, after):
    if text.count(before) != 1:
        raise ValueError("Review the mutation against the current declaration.")
    return text.replace(before, after)


def main():
    solution = (LEAN / "PalomarSolution.lean").read_text(encoding="utf8")
    weak = replace_once(
        solution,
        "(can : ∃ y : Nat, y < 32 ∧ (((m ||| bit32 x) ||| b) &&& bit32 y) = 0)",
        "(can : True)",
    )
    weak = replace_once(
        weak,
        "=> exact MakerWins.movePlay m b x hx hf can ih",
        "=> exact MakerWins.movePlay m b x hx hf True.intro ih",
    )
    comparison = (LEAN / "Comparison.lean").read_bytes()
    with tempfile.TemporaryDirectory(dir=LEAN) as temp:
        work = Path(temp)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join((str(work), str(LEAN / ".lake/build/lib/lean")))
        env.pop("LEAN_SRC_PATH", None)

        def compile_module(name):
            return subprocess.run(
                ["lean", "-j1", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"],
                cwd=work, env=env, capture_output=True, encoding="utf8", timeout=600,
            )

        (work / "Comparison.lean").write_bytes(comparison)
        # Control for missing imports, wrong toolchain or a broken comparison proof.
        good = compile_module("Comparison")
        if good.returncode:
            raise RuntimeError(good.stdout + good.stderr)
        (work / "PalomarSolution.lean").write_bytes(weak.encode())
        altered = compile_module("PalomarSolution")
        if altered.returncode:
            raise RuntimeError("The weakened target should still compile.\n" +
                               altered.stdout + altered.stderr)
        result = compile_module("Comparison")
        output = result.stdout + result.stderr
        expected = ("Application type mismatch", "True", "IntervalGame.Free",
                    "IntervalGame.Wins.continueWith")
        if result.returncode == 0 or not all(word in output for word in expected):
            raise RuntimeError("Expected rejection at the missing reply witness.\n" + output)
    print("PASS. The weaker target compiled but failed the independent reply requirement.")


if __name__ == "__main__":
    main()
