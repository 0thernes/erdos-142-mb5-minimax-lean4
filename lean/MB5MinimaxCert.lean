module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
public import MB5Core
public import Opening0
public import Opening1
public import Opening2
public import Opening3
public import Opening4
public import Opening5
public import Opening6
public import Opening7
public import Opening8
public import Opening9
public import Opening10
public import Opening11
public import Opening12
public import Opening13
public import Opening14
public import Opening15

/-!
# Complete Pure-Kernel Zero-Mathlib Lean 4.35.0 Proof of `M_BF(5) ≤ 32`
Verifies ALL 16 Breaker openings (79,394 DAG nodes, 1,640,486 replies) plus board reversal
symmetry `x ↦ 31 - x`, certifying that Maker has a forced winning strategy in the
Breaker-First 5-AP Maker–Breaker game on `{0, ..., 31}` with ZERO C++ TCB, ZERO `sorry`,
ZERO `native_decide`, and strictly standard Lean axioms.
-/
namespace MB5MinimaxCert
open MB5Cert
@[expose] public section

private theorem wins_lt16 (b : Nat) (hb : b < 16) : MakerWins 0 (bit32 b) := by
  match b, hb with
  | 0, _ => exact MB5Opening0.opening_wins
  | 1, _ => exact MB5Opening1.opening_wins
  | 2, _ => exact MB5Opening2.opening_wins
  | 3, _ => exact MB5Opening3.opening_wins
  | 4, _ => exact MB5Opening4.opening_wins
  | 5, _ => exact MB5Opening5.opening_wins
  | 6, _ => exact MB5Opening6.opening_wins
  | 7, _ => exact MB5Opening7.opening_wins
  | 8, _ => exact MB5Opening8.opening_wins
  | 9, _ => exact MB5Opening9.opening_wins
  | 10, _ => exact MB5Opening10.opening_wins
  | 11, _ => exact MB5Opening11.opening_wins
  | 12, _ => exact MB5Opening12.opening_wins
  | 13, _ => exact MB5Opening13.opening_wins
  | 14, _ => exact MB5Opening14.opening_wins
  | 15, _ => exact MB5Opening15.opening_wins
  | n + 16, h => omega

/-- **Main Theorem (`M_BF(5) ≤ 32`):** For EVERY Breaker opening `b ∈ {0, ..., 31}` on the
32-point interval, Maker has a verified forced winning strategy in the 5-AP Maker–Breaker game. -/
theorem mb5_32_maker_wins (b : Fin 32) : MakerWins 0 (bit32 b.val) := by
  if h : b.val < 16 then
    exact wins_lt16 b.val h
  else
    have hrev := makerWins_rev 0 (bit32 (31 - b.val)) (wins_lt16 (31 - b.val) (by omega))
    have h0 : revMask 0 = 0 := rfl
    have h1 : revMask (bit32 (31 - b.val)) = bit32 b.val := by
      rw [revMask_bit32 (31 - b.val) (by omega)]
      have : 31 - (31 - b.val) = b.val := by omega
      rw [this]
    rw [h0, h1] at hrev
    exact hrev

end
end MB5MinimaxCert
