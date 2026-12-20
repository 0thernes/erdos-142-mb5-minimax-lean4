/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

PALOMAR SOLUTION FILE (`PalomarSolution.lean`) — M_BF(5) <= 32.
Discharges `target_mb5_32_maker_wins` with byte-exact signature, zero `sorry`,
zero `admit`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/
module

public import Strict

@[expose] public section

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
      (can : ∃ y : Nat, y < 32 ∧ (((m ||| bit32 x) ||| b) &&& bit32 y) = 0)
      (hnext : ∀ y : Nat, y < 32 →
        (((m ||| bit32 x) ||| b) &&& bit32 y) = 0 →
        MakerWins (m ||| bit32 x) (b ||| bit32 y)) :
      MakerWins m b

private theorem lift_makerWins {m b : UInt32} (h : Terminal.StrictWin m b) : MakerWins m b := by
  induction h with
  | already m b hw => exact MakerWins.already m b hw
  | moveWin m b x hx hf hw => exact MakerWins.moveWin m b x hx hf hw
  | movePlay m b x hx hf can _ ih => exact MakerWins.movePlay m b x hx hf can ih

theorem target_mb5_32_maker_wins (b : Fin 32) :
    MakerWins 0 (bit32 b.val) :=
  lift_makerWins (Terminal.mb5_32_strict b)

end MB5MinimaxCert.Palomar
