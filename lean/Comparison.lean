-- SPDX-License-Identifier: Apache-2.0
import LastSquare
import PalomarSolution

/-! The public comparison predicate agrees with the interval game on *all* mask
pairs. In particular it cannot accept a last move just because no reply exists. -/
set_option autoImplicit false
namespace Comparison
open MB5MinimaxCert.Palomar

theorem rules_iff (m b : UInt32) : MakerWins m b ↔ IntervalGame.Wins m b := by
  constructor
  · intro h
    induction h with
    | already m b hw => exact .done m b ((MatchGame.line_iff m).mp hw)
    | moveWin m b x hx hf hw =>
      exact .finish m b x ⟨hx,hf⟩ ((MatchGame.line_iff _).mp hw)
    | movePlay m b x hx hf can _ ih =>
      exact .continueWith m b x ⟨hx,hf⟩ can (fun y fy => ih y fy.1 fy.2)
  · intro h
    induction h with
    | done m b hw => exact .already m b ((MatchGame.line_iff m).mpr hw)
    | finish m b x hx hw =>
      exact .moveWin m b x hx.1 hx.2 ((MatchGame.line_iff _).mpr hw)
    | continueWith m b x hx can _ ih =>
      exact .movePlay m b x hx.1 hx.2 can (fun y hy fy => ih y ⟨hy,fy⟩)

theorem last_iff {m b : UInt32} {x : Nat}
    (hx : IntervalGame.Free m b x) (only : ∀ y, IntervalGame.Free m b y → y = x) :
    MakerWins m b ↔ IntervalGame.Five (m ||| IntervalGame.mark x) :=
  (rules_iff m b).trans (LastSquare.last_iff hx only)

theorem issue_one : ¬ MakerWins 0x2718D599 0x58E72A66 :=
  fun win => LastSquare.issue_one ((rules_iff _ _).mp win)

theorem last_win : ¬ HasWin 2803422616 ∧ MakerWins 2803422616 1491544675 :=
  ⟨fun h => LastSquare.last_win.1 ((MatchGame.line_iff _).mp h),
   (rules_iff _ _).mpr LastSquare.last_win.2⟩

/-- Apply the actual comparison theorem and transport its conclusion back. -/
theorem from_target : IntervalGame.Claim :=
  fun b => (rules_iff 0 (bit32 b.val)).mp (target_mb5_32_maker_wins b)

#print axioms rules_iff
#print axioms last_iff
#print axioms issue_one
#print axioms last_win
#print axioms from_target

end Comparison
