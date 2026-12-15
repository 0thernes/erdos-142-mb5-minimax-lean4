# Pure-Kernel Zero-Mathlib Lean 4 Proof of $M_{\mathrm{BF}}(5) \le 32$

- **Author:** Alexander Stephen Donahue (`Alexander S. Donahue`)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)
- **Affiliation:** Independent Researcher, Spokane, Washington, USA
- **License:** Apache-2.0
- **Toolchain:** Zero-Mathlib Lean `v4.35.0` (zero `sorry`, zero `admit`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`)

## Theorem

Let the **Breaker-First 5-AP Maker–Breaker game** be played on $\{0, 1, \dots, 31\}$ (which contains exactly $112$ five-term arithmetic progressions). Breaker claims the first square $b \in \{0, \dots, 31\}$, after which Maker and Breaker alternate claiming unclaimed squares; Maker wins if Maker completes any 5-AP.

**Main Theorem (`MB5MinimaxCert.mb5_32_maker_wins` / `MB5MinimaxCert.Palomar.target_mb5_32_maker_wins`):**
For every Breaker opening $b \in \mathrm{Fin}\,32$, Maker has a forced winning strategy (`MakerWins 0 (bit32 b.val)`), proving $M_{\mathrm{BF}}(5) \le 32$ purely inside the Lean 4 kernel with **zero C++ trusted computing base**.

Combined with the matching $N = 31$ Breaker winning strategy verified in `erdos-142-atlas/lab/mb5_boundary/`, this closes $M_{\mathrm{BF}}(5) = 32$.

## Verification Architecture

- `lean/MB5Core.lean` (504 lines): Defines all 112 5-AP bitmasks on `UInt32`, the inductive game-tree predicate `MakerWins`, $O(1)$ bitwise leaf soundness (immediate 1-move wins and 2-threat forks), strong-induction DAG replay soundness, and board-reversal symmetry $x \mapsto 31 - x$.
- `lean/Opening0.lean` .. `lean/Opening15.lean` (95–291 lines each): All 16 symmetry-reduced Breaker openings (`79,394` DAG nodes, `1,640,486` Breaker replies), each verified purely by Lean's kernel without `native_decide`.
- `lean/MB5MinimaxCert.lean`: Combines all 16 openings with reversal symmetry to discharge every $b \in \mathrm{Fin}\,32$.
- `lean/PalomarChallenge.lean` & `lean/PalomarSolution.lean`: Zero-import statement contract (`trust_level: high`) and byte-exact solution wrapper.

## Reproduction

```bash
cd lean
lake build
lake env lean -DwarningAsError=true VerifyAxioms.lean
lake env leanchecker --fresh MB5MinimaxCert
lake env leanchecker --fresh PalomarSolution
```

## Honest Verification Boundaries

AI assistance was used for formalization and certificate emission under human direction. This work has not undergone external peer review. This finite threshold result leaves the unrestricted asymptotic formula sought in Erdős Problem #142 open.
