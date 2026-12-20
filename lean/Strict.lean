-- SPDX-License-Identifier: Apache-2.0
-- Adapted from MB5Core.lean and MB5MinimaxCert.lean, copyright 2026 Alexander Stephen Donahue.
-- Added a legal reply witness, strict replay, and a check of the no-reply boundary.
module
public import MB5MinimaxCert
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
namespace Terminal
open MB5Cert

def Replies (m b : UInt32) : Prop :=
  ∃ y : Nat, y < 32 ∧ ((m ||| b) &&& bit32 y) = 0

inductive StrictWin : UInt32 → UInt32 → Prop where
  | already (m b : UInt32) : HasWin m → StrictWin m b
  | moveWin (m b : UInt32) (x : Nat) (hx : x < 32)
      (hfree : ((m ||| b) &&& bit32 x) = 0)
      (hwin : HasWin (m ||| bit32 x)) :
      StrictWin m b
  | movePlay (m b : UInt32) (x : Nat) (hx : x < 32)
      (hfree : ((m ||| b) &&& bit32 x) = 0)
      (canReply : Replies (m ||| bit32 x) b)
      (hnext : ∀ y : Nat, y < 32 →
        (((m ||| bit32 x) ||| b) &&& bit32 y) = 0 →
        StrictWin (m ||| bit32 x) (b ||| bit32 y)) :
      StrictWin m b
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
    StrictWin m b := by
  apply StrictWin.already
  exact ⟨treeGet lineTree li, lineTree_mem li hli, already_of_need_zero _ _ hneed⟩

private theorem checkImm_sound (li x : Nat) (m b : UInt32)
    (hli : li < 112) (hx : x < 32)
    (hnb : (treeGet lineTree li &&& b) = 0)
    (hneed : (treeGet lineTree li &&& ~~~m) = bit32 x) :
    StrictWin m b := by
  have hfree : ((m ||| b) &&& bit32 x) = 0 := by
    apply bit_free_of_in_need (treeGet lineTree li) m b (bit32 x) hnb
    rw [hneed]
    exact UInt32.and_self
  apply StrictWin.moveWin m b x hx hfree
  exact ⟨treeGet lineTree li, lineTree_mem li hli, bit_or_subset_self _ _ _ hneed⟩

private theorem checkFork_sound (l1 l2 u v1 v2 : Nat) (m b : UInt32)
    (hl1 : l1 < 112) (hl2 : l2 < 112)
    (hu : u < 32) (hv1 : v1 < 32) (hv2 : v2 < 32)
    (huv1 : u ≠ v1) (huv2 : u ≠ v2) (hv12 : v1 ≠ v2)
    (hnb1 : (treeGet lineTree l1 &&& b) = 0)
    (hnb2 : (treeGet lineTree l2 &&& b) = 0)
    (hn1 : (treeGet lineTree l1 &&& ~~~m) = (bit32 u ||| bit32 v1))
    (hn2 : (treeGet lineTree l2 &&& ~~~m) = (bit32 u ||| bit32 v2)) :
    StrictWin m b := by
  have hfree_u : ((m ||| b) &&& bit32 u) = 0 := by
    apply bit_free_of_in_need (treeGet lineTree l1) m b (bit32 u) hnb1
    rw [hn1]; exact and_self_left_or _ _
  have hnext : Replies (m ||| bit32 u) b := by
    refine ⟨v1, hv1, ?_⟩
    apply bit_free_of_in_need (treeGet lineTree l1) (m ||| bit32 u) b (bit32 v1) hnb1
    rw [fork_after_u _ m (bit32 u) (bit32 v1) hn1 (bit32_disj u v1 hu hv1 huv1)]
    simp
  apply StrictWin.movePlay m b u hu hfree_u hnext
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

-- Traverse the shared tree once, independently of numeric indexing.
def populated : Tree Node → Bool
  | .leaf v => !v.replies.isEmpty
  | .node l r => populated l && populated r

theorem populated_get (d : Tree Node) (h : populated d = true) (i : Nat) :
    (treeGet d i).replies.isEmpty = false := by
  induction d generalizing i with
  | leaf v => simpa [populated, treeGet] using h
  | node l r hl hr =>
    simp only [populated, Bool.and_eq_true] at h
    rw [treeGet]
    split
    · exact hl h.1 _
    · exact hr h.2 _

private theorem exists_reply (d : Tree Node) (i : Nat) (m b : UInt32)
    (k : Nat) (rs : List Nat) (ok : checkRepliesLoop d i m b k rs = true)
    (ne : rs.isEmpty = false) : Replies m b := by
  induction k with
  | zero =>
    have he : rs.isEmpty = true := ok
    rw [ne] at he
    contradiction
  | succ k ih =>
    by_cases hf : ((m ||| b) &&& bit32 (31-k)) = 0
    · exact ⟨31-k, by omega, hf⟩
    · apply ih
      rw [checkRepliesLoop.eq_def] at ok
      simpa only [beq_iff_eq, hf, ite_false] using ok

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
    (ih : ∀ j, j < curIdx → StrictWin (treeGet dag j).m (treeGet dag j).b)
    (hc : checkReply dag curIdx m2 b2 code = true) :
    StrictWin m2 b2 := by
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
    (ih : ∀ j, j < curIdx → StrictWin (treeGet dag j).m (treeGet dag j).b)
    (k : Nat) (hk : k ≤ 32) (rs : List Nat)
    (hl : checkRepliesLoop dag curIdx m2 b k rs = true) :
    ∀ y : Nat, 32 - k ≤ y → y < 32 → (((m2 ||| b) &&& bit32 y) = 0) →
      StrictWin m2 (b ||| bit32 y) := by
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

theorem strict_sound (dag : Tree Node) (N : Nat) (pop : populated dag = true)
    (hall : checkRange dag 0 N = true) :
    ∀ i : Nat, i < N → StrictWin (treeGet dag i).m (treeGet dag i).b := by
  intro i
  induction i using Nat.strongRecOn with
  | ind idx ih =>
    intro hidx
    have hnd := checkRange_get dag 0 N idx hall (Nat.zero_le _) (by omega)
    unfold checkNode at hnd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnd
    apply StrictWin.movePlay _ _ (treeGet dag idx).x hnd.1.1 hnd.1.2 (exists_reply dag idx _ _ 32 _ hnd.2 (populated_get dag pop idx))
    intro y hy hfy
    exact checkRepliesLoop_sound dag idx _ _ (fun j hj => ih j hj (by omega))
      32 (Nat.le_refl 32) (treeGet dag idx).replies hnd.2 y (by omega) hy hfy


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

theorem strict_rev (m b : UInt32) (h : StrictWin m b) : StrictWin (revMask m) (revMask b) := by
  induction h with
  | already m b hw => exact StrictWin.already _ _ (hasWin_rev m hw)
  | moveWin m b x hx hfree hw =>
    have hfx : ((revMask m ||| revMask b) &&& bit32 (31 - x)) = 0 := by
      rw [← revMask_bit32 x hx, ← revMask_or, ← revMask_and, hfree, revMask_zero]
    apply StrictWin.moveWin _ _ (31 - x) (by omega) hfx
    rw [← revMask_bit32 x hx, ← revMask_or]
    exact hasWin_rev _ hw
  | movePlay m b x hx hfree can _ ih =>
    have hfx : ((revMask m ||| revMask b) &&& bit32 (31 - x)) = 0 := by
      rw [← revMask_bit32 x hx, ← revMask_or, ← revMask_and, hfree, revMask_zero]
    have canR : Replies (revMask m ||| bit32 (31 - x)) (revMask b) := by
      obtain ⟨y, hy, hf⟩ := can
      refine ⟨31-y, by omega, ?_⟩
      rw [← revMask_bit32 x hx, ← revMask_or, ← revMask_or, ← revMask_bit32 y hy,
        ← revMask_and, hf, revMask_zero]
    apply StrictWin.movePlay _ _ (31 - x) (by omega) hfx canR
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

open MB5Opening0 in
theorem first0 : StrictWin 0 (bit32 0) := by
  have pop : populated dag = true := by rfl
  exact strict_sound dag 3501 pop opening_valid 3500 (by decide)

open MB5Opening1 in
theorem first1 : StrictWin 0 (bit32 1) := by
  have pop : populated dag = true := by rfl
  exact strict_sound dag 3023 pop opening_valid 3022 (by decide)

open MB5Opening2 in
theorem first2 : StrictWin 0 (bit32 2) := by
  have pop : populated dag = true := by rfl
  exact strict_sound dag 3008 pop opening_valid 3007 (by decide)

open MB5Opening3 in
theorem first3 : StrictWin 0 (bit32 3) := by
  have pop : populated dag = true := by rfl
  exact strict_sound dag 3253 pop opening_valid 3252 (by decide)

open MB5Opening4 in
theorem first4 : StrictWin 0 (bit32 4) := by
  have pop : populated dag = true := by rfl
  exact strict_sound dag 3287 pop opening_valid 3286 (by decide)

open MB5Opening5 in
theorem first5 : StrictWin 0 (bit32 5) := by
  have pop : populated dag = true := by rfl
  exact strict_sound dag 3238 pop opening_valid 3237 (by decide)

open MB5Opening6 in
theorem first6 : StrictWin 0 (bit32 6) := by
  have pop : populated dag = true := by rfl
  exact strict_sound dag 3624 pop opening_valid 3623 (by decide)

open MB5Opening7 in
theorem first7 : StrictWin 0 (bit32 7) := by
  have pop : populated dag = true := by rfl
  exact strict_sound dag 3725 pop opening_valid 3724 (by decide)

open MB5Opening8 in
theorem first8 : StrictWin 0 (bit32 8) := by
  have pop : populated dag = true := by rfl
  exact strict_sound dag 5268 pop opening_valid 5267 (by decide)

open MB5Opening9 in
theorem first9 : StrictWin 0 (bit32 9) := by
  have pop : populated dag = true := by rfl
  exact strict_sound dag 5347 pop opening_valid 5346 (by decide)

open MB5Opening10 in
theorem first10 : StrictWin 0 (bit32 10) := by
  have pop : populated dag = true := by rfl
  exact strict_sound dag 4611 pop opening_valid 4610 (by decide)

open MB5Opening11 in
theorem first11 : StrictWin 0 (bit32 11) := by
  have pop : populated dag = true := by rfl
  exact strict_sound dag 3798 pop opening_valid 3797 (by decide)

open MB5Opening12 in
theorem first12 : StrictWin 0 (bit32 12) := by
  have pop : populated dag = true := by rfl
  exact strict_sound dag 4855 pop opening_valid 4854 (by decide)

open MB5Opening13 in
theorem first13 : StrictWin 0 (bit32 13) := by
  have pop : populated dag = true := by rfl
  exact strict_sound dag 8812 pop opening_valid 8811 (by decide)

open MB5Opening14 in
theorem first14 : StrictWin 0 (bit32 14) := by
  have pop : populated dag = true := by rfl
  exact strict_sound dag 7974 pop opening_valid 7973 (by decide)

open MB5Opening15 in
theorem first15 : StrictWin 0 (bit32 15) := by
  have pop : populated dag = true := by rfl
  exact strict_sound dag 12070 pop opening_valid 12069 (by decide)
private theorem wins_lt16 (b : Nat) (hb : b < 16) : StrictWin 0 (bit32 b) := by
  match b, hb with
  | 0, _ => exact first0
  | 1, _ => exact first1
  | 2, _ => exact first2
  | 3, _ => exact first3
  | 4, _ => exact first4
  | 5, _ => exact first5
  | 6, _ => exact first6
  | 7, _ => exact first7
  | 8, _ => exact first8
  | 9, _ => exact first9
  | 10, _ => exact first10
  | 11, _ => exact first11
  | 12, _ => exact first12
  | 13, _ => exact first13
  | 14, _ => exact first14
  | 15, _ => exact first15
  | n + 16, h => omega

/-- **Main Theorem (`M_BF(5) ≤ 32`):** For EVERY Breaker opening `b ∈ {0, ..., 31}` on the
32-point interval, Maker has a verified forced winning strategy in the 5-AP Maker–Breaker game. -/
theorem mb5_32_strict (b : Fin 32) : StrictWin 0 (bit32 b.val) := by
  if h : b.val < 16 then
    exact wins_lt16 b.val h
  else
    have hrev := strict_rev 0 (bit32 (31 - b.val)) (wins_lt16 (31 - b.val) (by omega))
    have h0 : revMask 0 = 0 := rfl
    have h1 : revMask (bit32 (31 - b.val)) = bit32 b.val := by
      rw [revMask_bit32 (31 - b.val) (by omega)]
      have : 31 - (31 - b.val) = b.val := by omega
      rw [this]
    rw [h0, h1] at hrev
    exact hrev


#print axioms mb5_32_strict
end Terminal

/- Balanced last move on which the weak clause succeeds without an AP.
Maker has 15 squares, Breaker has 16, and the only unused square is 31. -/
namespace Boundary
open MB5Cert Terminal

def m : UInt32 := 1518766954
def b : UInt32 := 628716693
def card (v : UInt32) : Nat :=
  ((List.range 32).filter (fun i => (v &&& bit32 i) != 0)).length

theorem board : card m = 15 ∧ card b = 16 ∧ (m &&& b) = 0 ∧
    (m ||| b) = 2147483647 := by decide

theorem only (x : Nat) (hx : x < 32) (free : ((m ||| b) &&& bit32 x) = 0) : x = 31 := by
  have h : ∀ i : Fin 32, ((m ||| b) &&& bit32 i.val) = 0 → i.val = 31 := by decide
  exact h ⟨x, hx⟩ free

theorem full : ¬ Replies (m ||| bit32 31) b := by
  have h : ∀ i : Fin 32, (((m ||| bit32 31) ||| b) &&& bit32 i.val) ≠ 0 := by decide
  rintro ⟨i, hi, hf⟩
  exact h ⟨i,hi⟩ hf

theorem before : ¬ HasWin m := by unfold HasWin; decide
theorem afterMove : ¬ HasWin (m ||| bit32 31) := by unfold HasWin; decide

theorem separation : MakerWins m b ∧ ¬ StrictWin m b := by
  constructor
  · apply MakerWins.movePlay m b 31 (by decide) (by decide)
    intro y hy hfree
    exact False.elim (full ⟨y,hy,hfree⟩)
  · intro h
    cases h with
    | already _ _ hw => exact before hw
    | moveWin _ _ x hx hf hw =>
      rw [only x hx hf] at hw
      exact afterMove hw
    | movePlay _ _ x hx hf can _ =>
      rw [only x hx hf] at can
      exact full can

#print axioms separation
end Boundary
