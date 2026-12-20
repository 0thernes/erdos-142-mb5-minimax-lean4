-- SPDX-License-Identifier: Apache-2.0
-- Terminal-position checks for the corrected, independent game definition.
import MatchGame
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LastSquare
open IntervalGame

private theorem persists (u v w : UInt32) (h : u &&& v = u) :
    u &&& (v ||| w) = u := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have eq := congrArg (fun z => z.toBitVec.getLsbD i) h
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and,
    BitVec.getLsbD_or] at eq ⊢
  cases hu : u.toBitVec.getLsbD i <;> cases hv : v.toBitVec.getLsbD i <;> simp_all

private theorem old_free (m b : UInt32) (x y : Nat)
    (h : Free (m ||| mark x) b y) : Free m b y ∧ y ≠ x := by
  have aux (s t u v : UInt32) (a : ((s ||| u) ||| t) &&& v = 0) :
      (s ||| t) &&& v = 0 ∧ u &&& v = 0 := by
    constructor <;> apply UInt32.eq_of_toBitVec_eq <;> apply BitVec.eq_of_getLsbD_eq <;>
      intro i hi <;>
      have eq := congrArg (fun z => z.toBitVec.getLsbD i) a <;>
      simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and,
        BitVec.getLsbD_or, UInt32.toBitVec_zero, BitVec.getLsbD_zero] at eq ⊢ <;>
      cases hs : s.toBitVec.getLsbD i <;> cases ht : t.toBitVec.getLsbD i <;>
      cases hu : u.toBitVec.getLsbD i <;> cases hv : v.toBitVec.getLsbD i <;> simp_all
  obtain ⟨old, sep⟩ := aux m b (mark x) (mark y) h.2
  refine ⟨⟨h.1, old⟩, ?_⟩
  rintro rfl
  have nz : ∀ i : Fin 32, mark i.val &&& mark i.val ≠ 0 := by decide
  exact nz ⟨y,h.1⟩ sep

/-- When x is the only free square, a win is equivalent to a line after taking it. -/
theorem last_iff {m b : UInt32} {x : Nat}
    (hx : Free m b x) (only : ∀ y, Free m b y → y = x) :
    Wins m b ↔ Five (m ||| mark x) := by
  constructor
  · intro h
    cases h with
    | done _ _ win =>
      obtain ⟨a,d,hd,ha,marks⟩ := win
      exact ⟨a,d,hd,ha,fun i hi => persists _ _ _ (marks i hi)⟩
    | finish _ _ y hy win => rwa [← only y hy]
    | continueWith _ _ y _ can _ =>
      obtain ⟨z,hz⟩ := can
      obtain ⟨before,ne⟩ := old_free m b y z hz
      exact False.elim (ne ((only z before).trans (only y (by assumption)).symm))
  · exact Wins.finish m b x hx

private theorem board {m b : UInt32} {x : Nat}
    (h : Free m b x) (a : ∀ i : Fin 32, Free m b i.val → i.val = x) :
    Wins m b ↔ MB5Cert.HasWin (m ||| mark x) :=
  (last_iff h (fun y hy => a ⟨y,hy.1⟩ hy)).trans (MatchGame.line_iff _).symm

instance (m b : UInt32) (x : Nat) : Decidable (Free m b x) := by
  unfold Free
  infer_instance

/-- The one-free-square position from issue 1. -/
theorem issue_one : ¬ Wins 0x2718D599 0x58E72A66 := by
  rw [board (x := 31) (by decide) (by decide)]
  unfold MB5Cert.HasWin
  decide

/-- No initial line. Taking square 2 on the last move completes a line. -/
theorem last_win : ¬ Five 2803422616 ∧ Wins 2803422616 1491544675 := by
  rw [← MatchGame.line_iff, board (x := 2) (by decide) (by decide)]
  unfold MB5Cert.HasWin
  decide

#print axioms last_iff
#print axioms issue_one
#print axioms last_win
end LastSquare
