-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Alexander Stephen Donahue
-- Independent statement. No certificate, precomputed line list or tree definitions.
set_option autoImplicit false
namespace IntervalGame

def mark (x : Nat) : UInt32 := (1 : UInt32) <<< x.toUInt32

def Five (m : UInt32) : Prop :=
  ∃ a d : Nat, 1 ≤ d ∧ a + 4*d < 32 ∧
    ∀ i : Nat, i < 5 → mark (a + i*d) &&& m = mark (a + i*d)

def Free (m b : UInt32) (x : Nat) : Prop :=
  x < 32 ∧ (m ||| b) &&& mark x = 0

/-- A play which fills the board without a progression has no applicable rule. -/
inductive Wins : UInt32 → UInt32 → Prop where
  | done (m b : UInt32) : Five m → Wins m b
  | finish (m b : UInt32) (x : Nat) : Free m b x → Five (m ||| mark x) → Wins m b
  | continueWith (m b : UInt32) (x : Nat) :
      Free m b x →
      (∃ y : Nat, Free (m ||| mark x) b y) →
      (∀ y : Nat, Free (m ||| mark x) b y → Wins (m ||| mark x) (b ||| mark y)) →
      Wins m b

def Claim : Prop := ∀ b : Fin 32, Wins 0 (mark b.val)

end IntervalGame
