# Breaker-first five-term progressions on 32 squares

Maker can complete a five-term arithmetic progression on $\{0,\ldots,31\}$ against every Breaker opening. In this game Breaker takes the first square. The players then alternate taking one unclaimed square each. Maker wins upon completing a progression of positive common difference. A full board with no Maker progression ends the game in Breaker's favor.

**Scope.** The result here is $M_{\mathrm{BF}}(5)\le 32$. Establishing equality requires separate evidence for 31 squares. This finite game leaves the asymptotic question of Erdős #142 open.

[Paper](review/MB5-Terminal.pdf) · [LaTeX](review/MB5-Terminal.tex) · [Independent definition](lean/IntervalGame.lean) · [Proof](lean/MatchGame.lean) · [Checksums](CHECKSUMS.sha256) · [Citation](CITATION.cff)

## Why the terminal rule matters

In [version 1](https://github.com/0thernes/erdos-142-mb5-minimax-lean4/tree/68f6b8f12f60b61eb32edda578ab5b7743fd6463), the continuation rule asked whether every legal Breaker reply leads to a winning position. When no legal reply exists, that test succeeds even if Maker never forms a line. [Parity.lean](review/Parity.lean) proves that with the winning rules disabled, the old continuation rule alone accepts exactly the positions with an odd number of free squares. Every opening leaves 31 free squares.

**Version 2 changes the theorem.** The [challenge](lean/PalomarChallenge.lean) and [solution](lean/PalomarSolution.lean) now require a legal Breaker reply before play can continue. An immediate win still counts on the last square. [Issue 1](https://github.com/0thernes/erdos-142-mb5-minimax-lean4/issues/1) records the defect. The archived challenge and solution in the review folder let the parity test check the old statement. The historical theorem `MB5MinimaxCert.mb5_32_maker_wins` in [the original certificate layer](lean/MB5MinimaxCert.lean) still uses the weak predicate.

## What to verify

| Declaration | What it checks |
| --- | --- |
| [`Boundary.separation`](lean/Strict.lean) | A reachable last decision separates the old rule from the corrected rule. |
| [`Terminal.mb5_32_strict`](lean/Strict.lean) | The original 16 certificates pass a nonempty reply check. Reflection covers the remaining 16 openings. |
| [`MatchGame.line_iff` and `rules_iff`](lean/MatchGame.lean) | The enumerated line masks and the direct five-point definition agree. Both formulations of the guarded game agree. |
| [`MatchGame.interval_win`](lean/MatchGame.lean) | The conclusion is `IntervalGame.Claim`, defined without importing the certificate, its masks or its checker. |
| [`MB5MinimaxCert.Palomar.target_mb5_32_maker_wins`](lean/PalomarSolution.lean) | The guarded rule is carried into the comparison target. |
| [`Comparison.rules_iff` and `from_target`](lean/Comparison.lean) | The active comparison predicate agrees with the independent game on every mask pair. Its opening theorem implies the direct five-point claim. |
| [`Comparison.last_iff`, `issue_one` and `last_win`](lean/Comparison.lean) | The public predicate rejects the issue 1 draw and accepts the last-square win. |

## What carries over to the Atlas

[BoundaryTransfer.lean](lean/BoundaryTransfer.lean) connects 32-bit masks with sets of natural numbers. It proves `BreakerFirst.BF 32` in the [unchanged Atlas definitions](https://github.com/0thernes/erdos-142-atlas/blob/7e15fbaf11f65d5cd2e5de180e555d4f7bde500e/lab/mb5_boundary/BreakerFirst.lean), included here as [BreakerFirst.lean](lean/BreakerFirst.lean) under Apache-2.0. The source has Git blob ID `8a88fe78f22b512d0f876046d299311ae651ed10`.

The remaining hypothesis of `BoundaryTransfer.threshold_of_lower` is `∀ x, x < 15 → ¬Reply 31 15 x`. All these coordinates start at zero. The [31-cell search](https://github.com/0thernes/erdos-142-atlas/blob/7e15fbaf11f65d5cd2e5de180e555d4f7bde500e/lab/mb5_boundary/check31.cpp) uses one-based coordinates in its output. Its computation is separate from the Lean proof. The conditional threshold theorem leaves that hypothesis explicit.

## The final move

For **any pair of masks with exactly one free square** x, Maker wins if and only if adding x leaves Maker with five points in arithmetic progression. The equivalence includes the case in which a line already exists. It is independent of the opening strategy.

[Proof in Lean](lean/LastSquare.lean) · [Three-page proof and Atlas transfer](review/LastSquare.pdf) · [TeX source](review/LastSquare.tex) · [Dependencies](review/LastSquare.axioms.txt)

| Test | Maker mask | Breaker mask | Free square | Expected result |
|---|---:|---:|---:|---|
| [Issue 1](https://github.com/0thernes/erdos-142-mb5-minimax-lean4/issues/1) | 655938969 | 1491544678 | 31 | No win after filling the board |
| Winning last move | 2803422616 | 1491544675 | 2 | Maker completes 2, 8, 14, 20, 26 |

## Reproduce the checks

Use Python 3.12, elan, Lean 4.35.0 and Lake. The package has no Mathlib dependency. From a clean checkout run the following commands.

```sh
sha256sum -c CHECKSUMS.sha256
python -I -B review/replay.py
python -I -B review/parity_check.py
cd lean
lake build
lake env lean -j1 -DwarningAsError=true LastSquare.lean > ../last-square.actual
diff -u ../review/LastSquare.axioms.txt ../last-square.actual
lake env lean -j1 -DwarningAsError=true VerifyAxioms.lean > ../target.actual
diff -u ../review/VerifyAxioms.axioms.txt ../target.actual
lake env lean -j1 -DwarningAsError=true Comparison.lean > ../comparison.actual
diff -u ../review/Comparison.axioms.txt ../comparison.actual
lake env lean -j1 -DwarningAsError=true BoundaryTransfer.lean > ../transfer.actual
diff -u ../review/BoundaryTransfer.axioms.txt ../transfer.actual
lake env leanchecker --fresh MatchGame
lake env leanchecker --fresh PalomarSolution
lake env leanchecker --fresh LastSquare
lake env leanchecker --fresh Comparison
lake env leanchecker --fresh BreakerFirst
lake env leanchecker --fresh BoundaryTransfer
cd ..
python -I -B review/bridge_check.py
python -I -B review/test_guard.py
```

The independent Python replay parses the 16 opening files, reconstructs all 112 progressions and checks 79,394 reachable nodes and 1,640,486 replies. Stored nodes have at least four replies. The reply count excludes implicit replies inside forks. Controls cover a drawn last square, a last-square win, an occupied move, a missing reply and an invalid child. The no-line control tests each opening.

The [guard regression](review/test_guard.py) first checks the unmodified comparison. In a temporary directory it then replaces the legal-reply witness by `True`. The opening theorem still compiles. The test requires the independent comparison to reject that change at the reply witness. All proof sources in the checkout remain unchanged. Rebuild the accompanying three-page note with `tectonic review/LastSquare.tex`.

The comparison equivalence, the last-square criterion and both terminal examples use only `propext` and `Quot.sound`. The corrected opening theorem and the independent interval theorem report `propext`, `Classical.choice` and `Quot.sound`. The challenge file is a comparison template containing one intentional `sorry`. It is excluded from the proof targets. The independently compiled parity test has no proof imports. The checksum file covers the archive contents apart from itself. For provenance, record the Git commit as well as the file digests.

Alexander Stephen Donahue · [ORCID](https://orcid.org/0009-0006-8168-9648) · Apache-2.0. The author used AI assistance for implementation, verification and writing. Independent peer review has yet to take place.
