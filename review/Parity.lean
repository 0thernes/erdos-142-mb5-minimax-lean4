-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Alexander Stephen Donahue
-- Definitions through MakerWins agree with the pinned Challenge and Solution.
set_option autoImplicit false
namespace MB5MinimaxCert.Palomar

def ap5Mask (lo d : Nat) : UInt32 :=
  (1 <<< lo.toUInt32) |||
  (1 <<< (lo + d).toUInt32) |||
  (1 <<< (lo + 2 * d).toUInt32) |||
  (1 <<< (lo + 3 * d).toUInt32) |||
  (1 <<< (lo + 4 * d).toUInt32)

def lines32List : List UInt32 :=
  ((List.range 32).flatMap fun lo =>
    (List.range 8).filterMap fun k =>
      let d := k + 1
      if lo + 4 * d < 32 then some (ap5Mask lo d) else none)

def HasWin (m : UInt32) : Prop :=
  ∃ L ∈ lines32List, (L &&& m) = L

def bit32 (x : Nat) : UInt32 :=
  (1 : UInt32) <<< x.toUInt32

inductive MakerWins : UInt32 → UInt32 → Prop where
  | already (m b : UInt32) : HasWin m → MakerWins m b
  | moveWin (m b : UInt32) (x : Nat) (hx : x < 32)
      (hfree : ((m ||| b) &&& bit32 x) = 0)
      (hwin : HasWin (m ||| bit32 x)) :
      MakerWins m b
  | movePlay (m b : UInt32) (x : Nat) (hx : x < 32)
      (hfree : ((m ||| b) &&& bit32 x) = 0)
      (hnext : ∀ y : Nat, y < 32 →
        (((m ||| bit32 x) ||| b) &&& bit32 y) = 0 →
        MakerWins (m ||| bit32 x) (b ||| bit32 y)) :
      MakerWins m b

namespace Parity

/-- This inductive predicate has no winning lines and no terminal constructor. -/
inductive Bare : UInt32 → UInt32 → Prop where
  | play (m b : UInt32) (x : Nat) (hx : x < 32)
      (free : ((m ||| b) &&& bit32 x) = 0)
      (next : ∀ y : Nat, y < 32 →
        (((m ||| bit32 x) ||| b) &&& bit32 y) = 0 →
        Bare (m ||| bit32 x) (b ||| bit32 y)) : Bare m b

def Available (v : UInt32) (xs : List Nat) : Prop :=
  xs.Nodup ∧ ∀ y, y ∈ xs ↔ y < 32 ∧ v &&& bit32 y = 0

theorem split (a b c : UInt32) :
    (a ||| b) &&& c = 0 ↔ a &&& c = 0 ∧ b &&& c = 0 := by
  simp only [← UInt32.toNat_inj, UInt32.toNat_or, UInt32.toNat_and,
    UInt32.toNat_zero, Nat.and_or_distrib_right, Nat.or_eq_zero_iff]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem distinct (x y : Nat) (hx : x < 32) (hy : y < 32) :
    bit32 x &&& bit32 y = 0 ↔ y ≠ x := by
  have aux : ∀ i j : Fin 32, bit32 i.val &&& bit32 j.val = 0 ↔ j.val ≠ i.val := by
    decide
  exact aux ⟨x,hx⟩ ⟨y,hy⟩

theorem takeOne {v : UInt32} {xs : List Nat} (h : Available v xs)
    {x : Nat} (hx : x ∈ xs) : Available (v ||| bit32 x) (xs.erase x) := by
  refine ⟨List.Nodup.erase x h.1, ?_⟩
  intro y
  rw [h.1.mem_erase_iff, h.2 y, split]
  have hx' := ((h.2 x).mp hx).1
  constructor
  · rintro ⟨hy, hy', f⟩
    exact ⟨hy', f, (distinct x y hx' hy').mpr hy⟩
  · rintro ⟨hy', f, hy⟩
    exact ⟨(distinct x y hx' hy').mp hy, hy', f⟩

theorem takeMaker {m b : UInt32} {xs : List Nat} (h : Available (m ||| b) xs)
    {x : Nat} (hx : x ∈ xs) : Available ((m ||| bit32 x) ||| b) (xs.erase x) := by
  rw [UInt32.or_assoc, UInt32.or_comm (bit32 x), ← UInt32.or_assoc]
  exact takeOne h hx

theorem of_odd (n : Nat) (m b : UInt32) (xs : List Nat)
    (h : Available (m ||| b) xs) (l : xs.length = 2*n + 1) : Bare m b := by
  induction n generalizing m b xs with
  | zero =>
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0 < xs.length by omega)
    obtain ⟨hx',fx⟩ := (h.2 x).mp hx
    apply Bare.play m b x hx' fx
    intro y hy fy
    have yl := List.length_pos_of_mem (((takeMaker h hx).2 y).mpr ⟨hy,fy⟩)
    rw [List.length_erase_of_mem hx] at yl
    omega
  | succ n ih =>
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0 < xs.length by omega)
    obtain ⟨hx',fx⟩ := (h.2 x).mp hx
    apply Bare.play m b x hx' fx
    intro y hy fy
    have h' := takeMaker h hx
    have ym := (h'.2 y).mpr ⟨hy,fy⟩
    have h'' := takeOne h' ym
    rw [UInt32.or_assoc (m ||| bit32 x) b] at h''
    exact ih _ _ _ h'' (by rw [List.length_erase_of_mem ym, List.length_erase_of_mem hx]; omega)

theorem is_odd {m b : UInt32} (win : Bare m b)
    (xs : List Nat) (h : Available (m ||| b) xs) : ∃ n : Nat, xs.length = 2*n+1 := by
  induction win generalizing xs with
  | play m b x hx fx _ ih =>
    have xm := (h.2 x).mpr ⟨hx,fx⟩
    have h' := takeMaker h xm
    have lx := List.length_erase_of_mem xm
    by_cases pos : 0 < (xs.erase x).length
    · obtain ⟨y,ym⟩ := List.exists_mem_of_length_pos pos
      obtain ⟨hy,fy⟩ := (h'.2 y).mp ym
      have h'' := takeOne h' ym
      rw [UInt32.or_assoc (m ||| bit32 x) b] at h''
      obtain ⟨n,hn⟩ := ih y hy fy _ h''
      rw [List.length_erase_of_mem ym] at hn
      exact ⟨n+1, by omega⟩
    · have xl := List.length_pos_of_mem xm
      exact ⟨0, by omega⟩

theorem iff_odd (m b : UInt32) (xs : List Nat) (h : Available (m ||| b) xs) :
    Bare m b ↔ ∃ n : Nat, xs.length = 2*n+1 := by
  constructor
  · exact fun w => is_odd w xs h
  · rintro ⟨n,hn⟩
    exact of_odd n m b xs h hn

theorem no_lines_needed (b : Fin 32) : Bare 0 (bit32 b.val) := by
  have full : Available 0 (List.range 32) := by
    refine ⟨List.nodup_range, ?_⟩
    intro i
    simp [List.mem_range, UInt32.zero_and]
  have bm : b.val ∈ List.range 32 := List.mem_range.mpr b.isLt
  exact of_odd 15 0 (bit32 b.val) _ (takeOne full bm)
    (by rw [List.length_erase_of_mem bm, List.length_range])

/-- The control with a genuine existential reply condition never accepts. -/
inductive GuardedBare : UInt32 → UInt32 → Prop where
  | play (m b : UInt32) (x : Nat) (hx : x < 32)
      (free : ((m ||| b) &&& bit32 x) = 0)
      (existsReply : ∃ y : Nat, y < 32 ∧ (((m ||| bit32 x) ||| b) &&& bit32 y) = 0)
      (next : ∀ y : Nat, y < 32 →
        (((m ||| bit32 x) ||| b) &&& bit32 y) = 0 →
        GuardedBare (m ||| bit32 x) (b ||| bit32 y)) : GuardedBare m b

theorem no_guarded (m b : UInt32) : ¬ GuardedBare m b := by
  intro w
  induction w with
  | play _ _ _ _ _ can _ ih =>
    obtain ⟨y,hy,fy⟩ := can
    exact ih y hy fy

theorem transfer {m b : UInt32} (w : Bare m b) : MakerWins m b := by
  induction w with
  | play m b x hx fx _ ih => exact MakerWins.movePlay m b x hx fx ih

end Parity

theorem target_mb5_32_maker_wins (b : Fin 32) :
    MakerWins 0 (bit32 b.val) :=
  Parity.transfer (Parity.no_lines_needed b)

#print axioms Parity.iff_odd
#print axioms Parity.no_lines_needed
#print axioms Parity.no_guarded
#print axioms target_mb5_32_maker_wins
end MB5MinimaxCert.Palomar
