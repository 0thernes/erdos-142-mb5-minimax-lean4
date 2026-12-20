-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Alexander Stephen Donahue
import IntervalGame
import Strict
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace MatchGame
open IntervalGame MB5Cert Terminal

theorem covers_or (x y m : UInt32) :
    (x ||| y) &&& m = (x ||| y) ↔ (x &&& m = x ∧ y &&& m = y) := by
  constructor
  · intro h
    constructor <;> apply UInt32.eq_of_toBitVec_eq <;> apply BitVec.eq_of_getLsbD_eq <;>
      intro i hi <;>
      have hb := congrArg (fun z => z.toBitVec.getLsbD i) h <;>
      simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and,
        BitVec.getLsbD_or] at hb ⊢ <;>
      cases hx : x.toBitVec.getLsbD i <;> cases hy : y.toBitVec.getLsbD i <;>
        cases hm : m.toBitVec.getLsbD i <;> simp_all
  · rintro ⟨hx,hy⟩
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, UInt32.toNat_or, Nat.and_or_distrib_right,
      ← UInt32.toNat_and, ← UInt32.toNat_and, hx, hy]

theorem covers_mask (a d : Nat) (m : UInt32) :
    ap5Mask a d &&& m = ap5Mask a d ↔
    ∀ i : Nat, i < 5 → mark (a+i*d) &&& m = mark (a+i*d) := by
  simp only [ap5Mask, covers_or]
  constructor
  · rintro ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · simpa only [mark, Nat.zero_mul, Nat.add_zero] using h0
    · simpa only [mark, Nat.one_mul] using h1
    · exact h2
    · exact h3
    · exact h4
  · intro h
    exact ⟨⟨⟨⟨by simpa only [mark, Nat.zero_mul, Nat.add_zero] using h 0 (by decide),
      by simpa only [mark, Nat.one_mul] using h 1 (by decide)⟩,
      h 2 (by decide)⟩,h 3 (by decide)⟩,h 4 (by decide)⟩

theorem line_iff (m : UInt32) : HasWin m ↔ Five m := by
  constructor
  · rintro ⟨L,hl,hc⟩
    obtain ⟨a,_,hrow⟩ := List.mem_flatMap.mp hl
    obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp hrow
    change (if a + 4*(k+1) < 32 then some (ap5Mask a (k+1)) else none) = some L at hk
    split at hk
    next valid =>
      have eq := Option.some.inj hk
      subst L
      exact ⟨a,k+1,by omega,valid,(covers_mask _ _ _).mp hc⟩
    next => contradiction
  · rintro ⟨a,d,hd,ha,hcover⟩
    refine ⟨ap5Mask a d, ?_, (covers_mask a d m).mpr hcover⟩
    apply List.mem_flatMap.mpr
    refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨d-1,List.mem_range.mpr (by omega), ?_⟩
    change (if a + 4*(d-1+1) < 32 then some (ap5Mask a (d-1+1)) else none) = _
    rw [show d-1+1 = d by omega, ite_eq_left ha]

theorem rules_iff (m b : UInt32) : StrictWin m b ↔ Wins m b := by
  constructor
  · intro h
    induction h with
    | already m b hw => exact .done m b ((line_iff m).mp hw)
    | moveWin m b x hx hf hw => exact .finish m b x ⟨hx,hf⟩ ((line_iff _).mp hw)
    | movePlay m b x hx hf can _ ih =>
      exact .continueWith m b x ⟨hx,hf⟩ can (fun y fy => ih y fy.1 fy.2)
  · intro h
    induction h with
    | done m b hw => exact .already m b ((line_iff m).mpr hw)
    | finish m b x hx hw => exact .moveWin m b x hx.1 hx.2 ((line_iff _).mpr hw)
    | continueWith m b x hx can _ ih =>
      exact .movePlay m b x hx.1 hx.2 can (fun y hy fy => ih y ⟨hy,fy⟩)

theorem interval_win : IntervalGame.Claim :=
  fun b => (rules_iff _ _).mp (mb5_32_strict b)

#print axioms line_iff
#print axioms rules_iff
#print axioms interval_win
end MatchGame
