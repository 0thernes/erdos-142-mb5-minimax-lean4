module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
/-!
# Certificate data and the historical game on 32 squares

The original MakerWins.movePlay accepts an empty reply set. Its soundness
lemmas alone cannot certify a win in the intended game. The guarded proof
uses these data in Strict.lean. Comparison.lean checks the public predicate
against the independent five-point rules. Only the upper bound is proved.
-/
set_option autoImplicit false

namespace MB5Cert

@[expose] public section

inductive Tree (α : Type) where
  | leaf (v : α)
  | node (l r : Tree α)

def treeGet {α : Type} : Tree α → Nat → α
  | .leaf v, _ => v
  | .node l r, i => if i % 2 == 0 then treeGet l (i / 2) else treeGet r (i / 2)

/-- Build the 5-AP bitmask `{lo, lo+d, lo+2d, lo+3d, lo+4d}` on `Fin 32`. -/
def ap5Mask (lo d : Nat) : UInt32 :=
  (1 <<< lo.toUInt32) |||
  (1 <<< (lo + d).toUInt32) |||
  (1 <<< (lo + 2 * d).toUInt32) |||
  (1 <<< (lo + 3 * d).toUInt32) |||
  (1 <<< (lo + 4 * d).toUInt32)

/-- Exact list of all 112 5-term arithmetic progressions in `{0, ..., 31}`. -/
def lines32List : List UInt32 :=
  ((List.range 32).flatMap fun lo =>
    (List.range 8).filterMap fun k =>
      let d := k + 1
      if lo + 4 * d < 32 then some (ap5Mask lo d) else none)

def lineTree : Tree UInt32 :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf (31 : UInt32)) (.leaf (4793344 : UInt32))) (.node (.leaf (17318416 : UInt32)) (.leaf (1227096064 : UInt32)))) (.node (.node (.leaf (18724 : UInt32)) (.leaf (507904 : UInt32))) (.leaf (599168 : UInt32)))) (.node (.node (.node (.leaf (682 : UInt32)) (.leaf (126976 : UInt32))) (.node (.leaf (1984 : UInt32)) (.leaf (130023424 : UInt32)))) (.node (.node (.leaf (559240 : UInt32)) (.leaf (2031616 : UInt32))) (.leaf (277094656 : UInt32))))) (.node (.node (.node (.node (.leaf (1082401 : UInt32)) (.leaf (698368 : UInt32))) (.node (.leaf (149792 : UInt32)) (.leaf (32505856 : UInt32)))) (.node (.node (.leaf (1082196484 : UInt32)) (.leaf (1015808 : UInt32))) (.leaf (7936 : UInt32)))) (.node (.node (.node (.leaf (34087042 : UInt32)) (.leaf (253952 : UInt32))) (.node (.leaf (69273664 : UInt32)) (.leaf (520093696 : UInt32)))) (.node (.node (.leaf (496 : UInt32)) (.leaf (44695552 : UInt32))) (.leaf (35791360 : UInt32)))))) (.node (.node (.node (.node (.node (.leaf (4681 : UInt32)) (.leaf (1108378624 : UInt32))) (.node (.leaf (992 : UInt32)) (.leaf (178782208 : UInt32)))) (.node (.node (.leaf (4329604 : UInt32)) (.leaf (76693504 : UInt32))) (.leaf (138547328 : UInt32)))) (.node (.node (.node (.leaf (139810 : UInt32)) (.leaf (19173376 : UInt32))) (.node (.leaf (299584 : UInt32)) (.leaf (260046848 : UInt32)))) (.node (.node (.leaf (136348168 : UInt32)) (.leaf (306774016 : UInt32))) (.leaf (174592 : UInt32))))) (.node (.node (.node (.node (.leaf (270549121 : UInt32)) (.leaf (143165440 : UInt32))) (.node (.leaf (34636832 : UInt32)) (.leaf (65011712 : UInt32)))) (.node (.node (.leaf (2728 : UInt32)) (.leaf (153387008 : UInt32))) (.leaf (1198336 : UInt32)))) (.node (.node (.node (.leaf (124 : UInt32)) (.leaf (38346752 : UInt32))) (.node (.leaf (3968 : UInt32)) (.leaf (2080374784 : UInt32)))) (.node (.node (.leaf (74896 : UInt32)) (.leaf (8126464 : UInt32))) (.leaf (31744 : UInt32))))))) (.node (.node (.node (.node (.node (.node (.leaf (341 : UInt32)) (.leaf (71582720 : UInt32))) (.node (.leaf (272696336 : UInt32)) (.leaf (16252928 : UInt32)))) (.node (.node (.leaf (279620 : UInt32)) (.leaf (5586944 : UInt32))) (.leaf (8947840 : UInt32)))) (.node (.node (.node (.leaf (9362 : UInt32)) (.leaf (1396736 : UInt32))) (.node (.leaf (21824 : UInt32)) (.leaf (1430257664 : UInt32)))) (.node (.node (.leaf (8659208 : UInt32)) (.leaf (22347776 : UInt32))) (.leaf (15872 : UInt32))))) (.node (.node (.node (.node (.leaf (17043521 : UInt32)) (.leaf (9586688 : UInt32))) (.node (.leaf (2236960 : UInt32)) (.leaf (357564416 : UInt32)))) (.node (.node (.leaf (248 : UInt32)) (.leaf (11173888 : UInt32))) (.leaf (87296 : UInt32)))) (.node (.node (.node (.leaf (541098242 : UInt32)) (.leaf (2793472 : UInt32))) (.node (.leaf (1090785344 : UInt32)) (.leaf (1040187392 : UInt32)))) (.node (.node (.leaf (5456 : UInt32)) (.leaf (613548032 : UInt32))) (.leaf (554189312 : UInt32)))))) (.node (.node (.node (.node (.node (.leaf (69905 : UInt32)) (.leaf (63488 : UInt32))) (.node (.leaf (10912 : UInt32)) (.leaf (2454192128 : UInt32)))) (.node (.node (.leaf (68174084 : UInt32)) (.leaf (1145323520 : UInt32))) (.leaf (2181570688 : UInt32)))) (.node (.node (.node (.leaf (2164802 : UInt32)) (.leaf (286330880 : UInt32))) (.node (.leaf (4473920 : UInt32)) (.leaf (2860515328 : UInt32)))) (.node (.node (.leaf (2164392968 : UInt32)) (.leaf (4063232 : UInt32))) (.leaf (2396672 : UInt32))))) (.node (.node (.node (.node (.leaf (62 : UInt32)) (.leaf (2216757248 : UInt32))) (.node (.leaf (545392672 : UInt32)) (.leaf (715128832 : UInt32)))) (.node (.node (.leaf (37448 : UInt32)) (.leaf (2290647040 : UInt32))) (.leaf (17895680 : UInt32)))) (.node (.node (.node (.leaf (1364 : UInt32)) (.leaf (572661760 : UInt32))) (.node (.leaf (43648 : UInt32)) (.leaf (4160749568 : UInt32)))) (.node (.node (.leaf (1118480 : UInt32)) (.leaf (89391104 : UInt32))) (.leaf (349184 : UInt32))))))))

theorem lines32List_len : lines32List.length = 112 := by decide

theorem lineTree_mem_fin (i : Fin 112) :
    treeGet lineTree i.val ∈ lines32List := by
  revert i
  decide

theorem lineTree_mem (i : Nat) (hi : i < 112) :
    treeGet lineTree i ∈ lines32List :=
  lineTree_mem_fin ⟨i, hi⟩

/-- Maker holds a complete 5-AP in `{0, ..., 31}`. -/
def HasWin (m : UInt32) : Prop :=
  ∃ L ∈ lines32List, (L &&& m) = L

def bit32 (x : Nat) : UInt32 := (1 : UInt32) <<< x.toUInt32

/-- Inductive Maker winning predicate (Maker to move from state `(m, b)`). -/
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

/-- O(1) bitwise helper lemmas proved once by finite case analysis over `UInt32` or bitmask identities. -/
private theorem bit_or_subset_self (L m x : UInt32)
    (h : (L &&& ~~~m) = x) : (L &&& (m ||| x)) = L := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hget := congrArg (fun v => v.toBitVec.getLsbD i) h
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not,
             BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at hget ⊢
  cases hL : L.toBitVec.getLsbD i <;> cases hm : m.toBitVec.getLsbD i <;> cases hx : x.toBitVec.getLsbD i <;>
    simp_all

private theorem bit_free_of_in_need (L m b x : UInt32)
    (hnb : (L &&& b) = 0) (hneed : (L &&& ~~~m) &&& x = x) :
    ((m ||| b) &&& x) = 0 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (fun v => v.toBitVec.getLsbD i) hnb
  have h2 := congrArg (fun v => v.toBitVec.getLsbD i) hneed
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not, UInt32.toBitVec_zero,
             BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero,
             hi, decide_true, Bool.true_and] at h1 h2 ⊢
  cases hL : L.toBitVec.getLsbD i <;> cases hm : m.toBitVec.getLsbD i <;>
    cases hb : b.toBitVec.getLsbD i <;> cases hx : x.toBitVec.getLsbD i <;> simp_all

private theorem already_of_need_zero (L m : UInt32) (h : (L &&& ~~~m) = 0) :
    (L &&& m) = L := by
  have h1 := bit_or_subset_self L m 0 h
  simpa using h1

private theorem and_self_left_or (a b : UInt32) : (a ||| b) &&& a = a := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> rfl

private theorem fork_after_u (L m u v : UInt32)
    (h : (L &&& ~~~m) = (u ||| v)) (hdisj : (u &&& v) = 0) :
    (L &&& ~~~(m ||| u)) = v := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (fun z => z.toBitVec.getLsbD i) h
  have h2 := congrArg (fun z => z.toBitVec.getLsbD i) hdisj
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not, UInt32.toBitVec_zero,
             BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero,
             hi, decide_true, Bool.true_and] at h1 h2 ⊢
  cases hL : L.toBitVec.getLsbD i <;> cases hm : m.toBitVec.getLsbD i <;>
    cases hu : u.toBitVec.getLsbD i <;> cases hv : v.toBitVec.getLsbD i <;> simp_all

private theorem bit32_toNat_fin (a : Fin 32) : (bit32 a.val).toNat = 2 ^ a.val := by
  revert a; decide

private theorem bit32_disj (a b : Nat) (ha : a < 32) (hb : b < 32) (hne : a ≠ b) :
    (bit32 a &&& bit32 b) = 0 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, bit32_toNat_fin ⟨a, ha⟩, bit32_toNat_fin ⟨b, hb⟩]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow]
  change (decide (a = i) && decide (b = i)) = Nat.testBit 0 i
  rw [Nat.zero_testBit]
  by_cases hai : a = i
  · subst hai; simp [hne.symm]
  · simp [hai]

private theorem line_unblocked_after_reply (L b y : UInt32)
    (hnb : (L &&& b) = 0) (hny : (L &&& y) = 0) : (L &&& (b ||| y)) = 0 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (fun z => z.toBitVec.getLsbD i) hnb
  have h2 := congrArg (fun z => z.toBitVec.getLsbD i) hny
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_zero,
             BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h1 h2 ⊢
  cases hL : L.toBitVec.getLsbD i <;> cases hb : b.toBitVec.getLsbD i <;> cases hy : y.toBitVec.getLsbD i <;> simp_all

private theorem line_disj_free_not_v (L m b u v y : UInt32)
    (hneed : (L &&& ~~~m) = (u ||| v))
    (hfree : (((m ||| u) ||| b) &&& y) = 0) (hvy : (v &&& y) = 0) :
    (L &&& y) = 0 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (fun z => z.toBitVec.getLsbD i) hneed
  have h2 := congrArg (fun z => z.toBitVec.getLsbD i) hfree
  have h3 := congrArg (fun z => z.toBitVec.getLsbD i) hvy
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not, UInt32.toBitVec_zero,
             BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero,
             hi, decide_true, Bool.true_and] at h1 h2 h3 ⊢
  cases hL : L.toBitVec.getLsbD i <;> cases hm : m.toBitVec.getLsbD i <;>
    cases hu : u.toBitVec.getLsbD i <;> cases hv : v.toBitVec.getLsbD i <;>
    cases hb : b.toBitVec.getLsbD i <;> cases hy : y.toBitVec.getLsbD i <;> simp_all

private theorem checkAlready_sound (li : Nat) (m b : UInt32)
    (hli : li < 112) (hneed : (treeGet lineTree li &&& ~~~m) = 0) :
    MakerWins m b := by
  apply MakerWins.already
  exact ⟨treeGet lineTree li, lineTree_mem li hli, already_of_need_zero _ _ hneed⟩

private theorem checkImm_sound (li x : Nat) (m b : UInt32)
    (hli : li < 112) (hx : x < 32)
    (hnb : (treeGet lineTree li &&& b) = 0)
    (hneed : (treeGet lineTree li &&& ~~~m) = bit32 x) :
    MakerWins m b := by
  have hfree : ((m ||| b) &&& bit32 x) = 0 := by
    apply bit_free_of_in_need (treeGet lineTree li) m b (bit32 x) hnb
    rw [hneed]
    exact UInt32.and_self
  apply MakerWins.moveWin m b x hx hfree
  exact ⟨treeGet lineTree li, lineTree_mem li hli, bit_or_subset_self _ _ _ hneed⟩

private theorem checkFork_sound (l1 l2 u v1 v2 : Nat) (m b : UInt32)
    (hl1 : l1 < 112) (hl2 : l2 < 112)
    (hu : u < 32) (hv1 : v1 < 32) (hv2 : v2 < 32)
    (huv1 : u ≠ v1) (huv2 : u ≠ v2) (hv12 : v1 ≠ v2)
    (hnb1 : (treeGet lineTree l1 &&& b) = 0)
    (hnb2 : (treeGet lineTree l2 &&& b) = 0)
    (hn1 : (treeGet lineTree l1 &&& ~~~m) = (bit32 u ||| bit32 v1))
    (hn2 : (treeGet lineTree l2 &&& ~~~m) = (bit32 u ||| bit32 v2)) :
    MakerWins m b := by
  have hfree_u : ((m ||| b) &&& bit32 u) = 0 := by
    apply bit_free_of_in_need (treeGet lineTree l1) m b (bit32 u) hnb1
    rw [hn1]; exact and_self_left_or _ _
  apply MakerWins.movePlay m b u hu hfree_u
  intro y hy hfy
  by_cases hyv1 : y = v1
  · -- Breaker took v1, so v2 is untouched (v1 != v2) -> win on l2 via v2!
    have hyv2 : v2 ≠ y := by omega
    have hvy2 : (bit32 v2 &&& bit32 y) = 0 := bit32_disj v2 y hv2 hy hyv2
    have hly2 : (treeGet lineTree l2 &&& bit32 y) = 0 :=
      line_disj_free_not_v (treeGet lineTree l2) m b (bit32 u) (bit32 v2) (bit32 y) hn2 hfy hvy2
    have hnb2' : (treeGet lineTree l2 &&& (b ||| bit32 y)) = 0 :=
      line_unblocked_after_reply _ b (bit32 y) hnb2 hly2
    have hn2' : (treeGet lineTree l2 &&& ~~~(m ||| bit32 u)) = bit32 v2 :=
      fork_after_u _ m (bit32 u) (bit32 v2) hn2 (bit32_disj u v2 hu hv2 huv2)
    exact checkImm_sound l2 v2 (m ||| bit32 u) (b ||| bit32 y) hl2 hv2 hnb2' hn2'
  · -- Breaker did not take v1 -> win on l1 via v1!
    have hvy1 : (bit32 v1 &&& bit32 y) = 0 := bit32_disj v1 y hv1 hy (fun h => hyv1 h.symm)
    have hly1 : (treeGet lineTree l1 &&& bit32 y) = 0 :=
      line_disj_free_not_v (treeGet lineTree l1) m b (bit32 u) (bit32 v1) (bit32 y) hn1 hfy hvy1
    have hnb1' : (treeGet lineTree l1 &&& (b ||| bit32 y)) = 0 :=
      line_unblocked_after_reply _ b (bit32 y) hnb1 hly1
    have hn1' : (treeGet lineTree l1 &&& ~~~(m ||| bit32 u)) = bit32 v1 :=
      fork_after_u _ m (bit32 u) (bit32 v1) hn1 (bit32_disj u v1 hu hv1 huv1)
    exact checkImm_sound l1 v1 (m ||| bit32 u) (b ||| bit32 y) hl1 hv1 hnb1' hn1'

/-- Packed DAG node: `(m, b, move, replyCodes)` -/
structure Node where
  m : UInt32
  b : UInt32
  x : Nat
  replies : List Nat

def checkReply (dag : Tree Node) (curIdx : Nat) (m2 b2 : UInt32) (code : Nat) : Bool :=
  let tag := code % 4
  let rest := code / 4
  if tag == 0 then
    rest < 112 && ((treeGet lineTree rest &&& ~~~m2) == 0)
  else if tag == 1 then
    let li := rest % 128
    let wx := rest / 128
    li < 112 && wx < 32 && ((treeGet lineTree li &&& b2) == 0) &&
      ((treeGet lineTree li &&& ~~~m2) == bit32 wx)
  else if tag == 2 then
    let l1 := rest % 128; let r1 := rest / 128
    let l2 := r1 % 128;   let r2 := r1 / 128
    let u  := r2 % 32;    let r3 := r2 / 32
    let v1 := r3 % 32;    let v2 := r3 / 32
    l1 < 112 && l2 < 112 && u < 32 && v1 < 32 && v2 < 32 &&
    u != v1 && u != v2 && v1 != v2 &&
    ((treeGet lineTree l1 &&& b2) == 0) &&
    ((treeGet lineTree l2 &&& b2) == 0) &&
    ((treeGet lineTree l1 &&& ~~~m2) == (bit32 u ||| bit32 v1)) &&
    ((treeGet lineTree l2 &&& ~~~m2) == (bit32 u ||| bit32 v2))
  else
    let ci := rest
    ci < curIdx &&
      let child := treeGet dag ci
      child.m == m2 && child.b == b2

def checkRepliesLoop (dag : Tree Node) (curIdx : Nat) (m2 b : UInt32) :
    Nat → List Nat → Bool
  | 0, rs => rs.isEmpty
  | k + 1, rs =>
    let y := 31 - k
    if (((m2 ||| b) &&& bit32 y) == 0) then
      match rs with
      | [] => false
      | c :: tl => checkReply dag curIdx m2 (b ||| bit32 y) c && checkRepliesLoop dag curIdx m2 b k tl
    else
      checkRepliesLoop dag curIdx m2 b k rs

def checkNode (dag : Tree Node) (idx : Nat) : Bool :=
  let nd := treeGet dag idx
  nd.x < 32 &&
  (((nd.m ||| nd.b) &&& bit32 nd.x) == 0) &&
  checkRepliesLoop dag idx (nd.m ||| bit32 nd.x) nd.b 32 nd.replies

def checkRange (dag : Tree Node) : Nat → Nat → Bool
  | _, 0 => true
  | start, k + 1 => checkNode dag start && checkRange dag (start + 1) k

private theorem checkRange_get (dag : Tree Node) (start len i : Nat)
    (h : checkRange dag start len = true) (hlo : start ≤ i) (hhi : i < start + len) :
    checkNode dag i = true := by
  induction len generalizing start with
  | zero => omega
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases heq : i = start
    · subst heq; exact h.1
    · exact ih (start + 1) h.2 (by omega) (by omega)

private theorem checkReply_sound (dag : Tree Node) (curIdx : Nat) (m2 b2 : UInt32) (code : Nat)
    (ih : ∀ j, j < curIdx → MakerWins (treeGet dag j).m (treeGet dag j).b)
    (hc : checkReply dag curIdx m2 b2 code = true) :
    MakerWins m2 b2 := by
  dsimp only [checkReply] at hc
  split at hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    exact checkAlready_sound _ m2 b2 hc.1 hc.2
  · split at hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      exact checkImm_sound _ _ m2 b2 hc.1.1.1 hc.1.1.2 hc.1.2 hc.2
    · split at hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hc
        exact checkFork_sound _ _ _ _ _ m2 b2
          hc.1.1.1.1.1.1.1.1.1.1.1 hc.1.1.1.1.1.1.1.1.1.1.2
          hc.1.1.1.1.1.1.1.1.1.2 hc.1.1.1.1.1.1.1.1.2 hc.1.1.1.1.1.1.1.2
          hc.1.1.1.1.1.1.2 hc.1.1.1.1.1.2 hc.1.1.1.1.2
          hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        have hchild := ih (code / 4) hc.1
        rw [hc.2.1, hc.2.2] at hchild
        exact hchild

private theorem checkRepliesLoop_sound (dag : Tree Node) (curIdx : Nat) (m2 b : UInt32)
    (ih : ∀ j, j < curIdx → MakerWins (treeGet dag j).m (treeGet dag j).b)
    (k : Nat) (hk : k ≤ 32) (rs : List Nat)
    (hl : checkRepliesLoop dag curIdx m2 b k rs = true) :
    ∀ y : Nat, 32 - k ≤ y → y < 32 → (((m2 ||| b) &&& bit32 y) = 0) →
      MakerWins m2 (b ||| bit32 y) := by
  induction k generalizing rs with
  | zero => intro y h1 h2; omega
  | succ k' ihk =>
    intro y hlo hhi hfy
    dsimp only [checkRepliesLoop] at hl
    by_cases hy : y = 31 - k'
    · subst hy
      rw [hfy] at hl
      simp only [beq_self_eq_true, ↓reduceIte] at hl
      cases rs with
      | nil => simp at hl
      | cons c tl =>
        simp only [Bool.and_eq_true] at hl
        exact checkReply_sound dag curIdx m2 (b ||| bit32 (31 - k')) c ih hl.1
    · by_cases hfreek : (((m2 ||| b) &&& bit32 (31 - k')) == 0) = true
      · simp only [hfreek, ↓reduceIte] at hl
        cases rs with
        | nil => simp at hl
        | cons c tl =>
          simp only [Bool.and_eq_true] at hl
          exact ihk (by omega) tl hl.2 y (by omega) hhi hfy
      · simp only [hfreek] at hl
        exact ihk (by omega) rs hl y (by omega) hhi hfy

theorem checkRange_sound (dag : Tree Node) (N : Nat)
    (hall : checkRange dag 0 N = true) :
    ∀ i : Nat, i < N → MakerWins (treeGet dag i).m (treeGet dag i).b := by
  intro i
  induction i using Nat.strongRecOn with
  | ind idx ih =>
    intro hidx
    have hnd := checkRange_get dag 0 N idx hall (Nat.zero_le _) (by omega)
    unfold checkNode at hnd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnd
    apply MakerWins.movePlay _ _ (treeGet dag idx).x hnd.1.1 hnd.1.2
    intro y hy hfy
    exact checkRepliesLoop_sound dag idx _ _ (fun j hj => ih j hj (by omega))
      32 (Nat.le_refl 32) (treeGet dag idx).replies hnd.2 y (by omega) hy hfy


/-! ### Board Reversal Symmetry (`x ↦ 31 - x`) -/

def revMask (m : UInt32) : UInt32 :=
  (List.range 32).foldl
    (fun acc i => if (m &&& bit32 i) != 0 then acc ||| bit32 (31 - i) else acc) 0

private theorem revMask_bit32_fin (i : Fin 32) :
    revMask (bit32 i.val) = bit32 (31 - i.val) := by
  revert i; decide

theorem revMask_bit32 (i : Nat) (hi : i < 32) :
    revMask (bit32 i) = bit32 (31 - i) :=
  revMask_bit32_fin ⟨i, hi⟩

private theorem revMask_zero : revMask 0 = 0 := rfl

private theorem revMask_testBit (m : UInt32) (j : Nat) (hj : j < 32) :
    (revMask m).toBitVec.getLsbD j = m.toBitVec.getLsbD (31 - j) := by
  -- Prove by invariant over foldl on `List.range k` for k <= 32!
  suffices h : ∀ (k : Nat) (hk : k ≤ 32) (acc : UInt32),
      ((List.range k).foldl
        (fun a i => if (m &&& bit32 i) != 0 then a ||| bit32 (31 - i) else a) acc).toBitVec.getLsbD j =
      (acc.toBitVec.getLsbD j || (decide (31 - j < k) && m.toBitVec.getLsbD (31 - j))) by
    have h32 := h 32 (Nat.le_refl 32) 0
    have hlt : 31 - j < 32 := by omega
    simpa [revMask, hlt] using h32
  intro k hk
  induction k with
  | zero => intro acc; simp
  | succ k ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hbit : ∀ (x : Nat) (hx : x < 32), (bit32 x).toBitVec.getLsbD j = decide (x = j) := by
      intro x hx
      have ht : (bit32 x).toNat = 2 ^ x := bit32_toNat_fin ⟨x, hx⟩
      change Nat.testBit (bit32 x).toNat j = decide (x = j)
      rw [ht, Nat.testBit_two_pow]
    have hmem : ((m &&& bit32 k) != 0) = m.toBitVec.getLsbD k := by
      have hk32 : k < 32 := by omega
      have ht : (bit32 k).toNat = 2 ^ k := bit32_toNat_fin ⟨k, hk32⟩
      cases hb : m.toBitVec.getLsbD k
      · have hzero : (m &&& bit32 k) = 0 := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_and, ht]
          apply Nat.eq_of_testBit_eq; intro t
          rw [Nat.testBit_and, Nat.testBit_two_pow]
          change (Nat.testBit m.toNat t && decide (k = t)) = Nat.testBit 0 t
          rw [Nat.zero_testBit]
          by_cases hkt : k = t
          · subst hkt
            have hm : Nat.testBit m.toNat k = m.toBitVec.getLsbD k := by rfl
            rw [hm, hb]; rfl
          · simp [hkt]
        simp [hzero]
      · have hne : (m &&& bit32 k) ≠ 0 := by
          intro hzero
          have hget := congrArg (fun v => Nat.testBit v.toNat k) hzero
          rw [UInt32.toNat_and, ht, Nat.testBit_and, Nat.testBit_two_pow] at hget
          have hm : Nat.testBit m.toNat k = m.toBitVec.getLsbD k := by rfl
          simp [hm, hb] at hget
        simp [hne]
    rw [hmem]
    have hprev := ih (by omega) acc
    by_cases hmk : m.toBitVec.getLsbD k = true
    · simp only [hmk, ↓reduceIte, UInt32.toBitVec_or, BitVec.getLsbD_or, hbit (31 - k) (by omega), hprev]
      by_cases hjk : 31 - j = k
      · have h1 : 31 - k = j := by omega
        have h2 : 31 - j < k + 1 := by omega
        have h3 : ¬(31 - j < k) := by omega
        subst hjk; simp [h1, h2, h3, hmk]
      · have h1 : 31 - k ≠ j := by omega
        have hlt_eq : (31 - j < k + 1) ↔ (31 - j < k) := by omega
        simp [h1, hlt_eq]
    · have hmkf : m.toBitVec.getLsbD k = false := by cases hm : m.toBitVec.getLsbD k <;> simp_all
      simp only [hmkf, Bool.false_eq_true, ↓reduceIte, hprev]
      by_cases hjk : 31 - j = k
      · subst hjk; simp [hmkf]
      · have hlt_eq : (31 - j < k + 1) ↔ (31 - j < k) := by omega
        simp [hlt_eq]

private theorem revMask_or (a b : UInt32) : revMask (a ||| b) = revMask a ||| revMask b := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, revMask_testBit _ j hj]

private theorem revMask_and (a b : UInt32) : revMask (a &&& b) = revMask a &&& revMask b := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, revMask_testBit _ j hj]

private theorem revMask_invol (a : UInt32) : revMask (revMask a) = a := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [revMask_testBit _ j hj, revMask_testBit _ (31 - j) (by omega)]
  have h : 31 - (31 - j) = j := by omega
  rw [h]

private theorem lines32List_rev_closed :
    lines32List.all (fun L => lines32List.contains (revMask L)) = true := by decide

private theorem revMask_mem_lines32 (L : UInt32) (hL : L ∈ lines32List) :
    revMask L ∈ lines32List := by
  have hall := List.all_eq_true.mp lines32List_rev_closed L hL
  exact List.contains_iff_mem.mp hall

private theorem hasWin_rev (m : UInt32) (h : HasWin m) : HasWin (revMask m) := by
  rcases h with ⟨L, hL, hsub⟩
  refine ⟨revMask L, revMask_mem_lines32 L hL, ?_⟩
  rw [← revMask_and, hsub]

theorem makerWins_rev (m b : UInt32) (h : MakerWins m b) : MakerWins (revMask m) (revMask b) := by
  induction h with
  | already m b hw => exact MakerWins.already _ _ (hasWin_rev m hw)
  | moveWin m b x hx hfree hw =>
    have hfx : ((revMask m ||| revMask b) &&& bit32 (31 - x)) = 0 := by
      rw [← revMask_bit32 x hx, ← revMask_or, ← revMask_and, hfree, revMask_zero]
    apply MakerWins.moveWin _ _ (31 - x) (by omega) hfx
    rw [← revMask_bit32 x hx, ← revMask_or]
    exact hasWin_rev _ hw
  | movePlay m b x hx hfree _ ih =>
    have hfx : ((revMask m ||| revMask b) &&& bit32 (31 - x)) = 0 := by
      rw [← revMask_bit32 x hx, ← revMask_or, ← revMask_and, hfree, revMask_zero]
    apply MakerWins.movePlay _ _ (31 - x) (by omega) hfx
    intro y hy hfy
    have hfy' : (((m ||| bit32 x) ||| b) &&& bit32 (31 - y)) = 0 := by
      have h0 : revMask (((revMask m ||| bit32 (31 - x)) ||| revMask b) &&& bit32 y) = 0 := by
        rw [hfy, revMask_zero]
      rw [revMask_and, revMask_or, revMask_or, revMask_invol, revMask_invol,
          revMask_bit32 y hy, ← revMask_bit32 x hx, revMask_invol] at h0
      exact h0
    have hres := ih (31 - y) (by omega) hfy'
    rw [revMask_or, revMask_or, revMask_bit32 x hx, revMask_bit32 (31 - y) (by omega)] at hres
    have hyy : 31 - (31 - y) = y := by omega
    rw [hyy] at hres
    exact hres

theorem checkRange_append (dag : Tree Node) (s a b : Nat)
    (ha : checkRange dag s a = true) (hb : checkRange dag (s + a) b = true) :
    checkRange dag s (a + b) = true := by
  induction a generalizing s with
  | zero => simpa using hb
  | succ k ih =>
    have hstep : k + 1 + b = (k + b) + 1 := by omega
    rw [hstep]
    simp only [checkRange, Bool.and_eq_true] at ha ⊢
    refine ⟨ha.1, ?_⟩
    have h2 : s + 1 + k = s + (k + 1) := by omega
    rw [← h2] at hb
    exact ih (s + 1) ha.2 hb

end
end MB5Cert
