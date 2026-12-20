-- SPDX-License-Identifier: Apache-2.0
import BreakerFirst
import Comparison

/-! Transfer from 32-bit masks to the Atlas game on predicates over natural
numbers. Only agreement below 32 is needed. The 31-square premise remains
explicit in the threshold theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace BoundaryTransfer
open BreakerFirst
open IntervalGame (mark Five Wins)

def Rep (m : UInt32) (A : Cells) : Prop :=
  ∀ i, i < 32 → (m.toBitVec.getLsbD i = true ↔ A i)

private theorem marked (x i : Nat) (hx : x < 32) (hi : i < 32) :
    (mark x).toBitVec.getLsbD i = decide (i = x) := by
  have h : ∀ a b : Fin 32, (mark a.val).toBitVec.getLsbD b.val =
      decide (b.val = a.val) := by decide
  exact h ⟨x,hx⟩ ⟨i,hi⟩

private theorem put {m : UInt32} {A : Cells} (r : Rep m A) {x : Nat} (hx : x < 32) :
    Rep (m ||| mark x) (add A x) := by
  intro i hi
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, marked x i hx hi,
    Bool.or_eq_true, decide_eq_true_eq, r i hi, add]

private theorem free_iff {m b : UInt32} {A B : Cells} (rm : Rep m A) (rb : Rep b B)
    (x : Nat) : IntervalGame.Free m b x ↔ BreakerFirst.Free 32 A B x := by
  constructor
  · rintro ⟨hx,h⟩
    have e := congrArg (fun z => z.toBitVec.getLsbD x) h
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_or,
      BitVec.getLsbD_or, marked x x hx hx, UInt32.toBitVec_zero, BitVec.getLsbD_zero,
      decide_true, Bool.and_true] at e
    exact ⟨hx,fun hm => by simp [(rm x hx).mpr hm] at e,
      fun hb => by simp [(rb x hx).mpr hb] at e⟩
  · rintro ⟨hx,hm,hb⟩
    refine ⟨hx,?_⟩
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_or,
      BitVec.getLsbD_or, marked x i hx hi, UInt32.toBitVec_zero, BitVec.getLsbD_zero]
    by_cases he : i = x
    · subst i
      have hm' : m.toBitVec.getLsbD x = false := by
        cases h : m.toBitVec.getLsbD x
        · rfl
        · exact False.elim (hm ((rm x hx).mp h))
      have hb' : b.toBitVec.getLsbD x = false := by
        cases h : b.toBitVec.getLsbD x
        · rfl
        · exact False.elim (hb ((rb x hx).mp h))
      simp [hm',hb']
    · simp [he]

private theorem hit {m : UInt32} {A : Cells} (r : Rep m A) (h : Five m) : Hit 32 A := by
  obtain ⟨a,d,hd,ha,cover⟩ := h
  have atPoint (i : Nat) (hi : i < 5) (bound : a + i*d < 32) : A (a+i*d) := by
    apply (r _ bound).mp
    have eq := congrArg (fun z => z.toBitVec.getLsbD (a+i*d)) (cover i hi)
    simpa only [UInt32.toBitVec_and, BitVec.getLsbD_and, marked _ _ bound bound,
      decide_true, Bool.true_and] using eq
  refine ⟨a,d,hd,ha,?_,?_,atPoint 2 (by decide) (by omega),
    atPoint 3 (by decide) (by omega),atPoint 4 (by decide) ha⟩
  · simpa using atPoint 0 (by decide) (by omega)
  · simpa using atPoint 1 (by decide) (by omega)

theorem transfer_win {m b : UInt32} {A B : Cells} (rm : Rep m A) (rb : Rep b B)
    (win : Wins m b) : Win 32 A B allMoves := by
  induction win generalizing A B with
  | done m b hw => exact .won (hit rm hw)
  | finish m b x hx hw =>
    exact .finish True.intro ((free_iff rm rb x).mp hx) (hit (put rm hx.1) hw)
  | continueWith m b x hx can _ ih =>
    have rm' := put rm hx.1
    refine .step True.intro ((free_iff rm rb x).mp hx) ?_ ?_
    · obtain ⟨y,hy⟩ := can
      exact ⟨y,(free_iff rm' rb y).mp hy⟩
    · intro y hy
      exact ih y ((free_iff rm' rb y).mpr hy) rm' (put rb hy.1)

theorem upper : BF 32 := by
  refine ⟨by decide,?_⟩
  intro b hb
  have r0 : Rep 0 empty := by
    intro i _
    simp [empty]
  have r1 : Rep (mark b) (single b) := by
    intro i hi
    simp only [marked b i hb hi, decide_eq_true_eq, single]
  exact transfer_win r0 r1 (Comparison.from_target ⟨b,hb⟩)

theorem threshold_of_lower (lower : ∀ x, x < 15 → ¬Reply 31 15 x) : Threshold 32 :=
  boundary32 lower (fun b hb => upper.2 b (by omega))

#print axioms transfer_win
#print axioms upper
#print axioms threshold_of_lower
end BoundaryTransfer
