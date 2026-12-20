-- SPDX-License-Identifier: Apache-2.0
import Std

/-!
# Breaker-first 5-AP thresholds

The board is `0, ..., n-1`. A proof of `Win` is a finite Maker strategy.
Every nonterminal round has a legal Breaker reply and covers *every*
legal reply. The first-move restriction resets after one round.
There are no passes. In particular, if the final move fails to make a
progression, the absence of replies does not give Maker a vacuous win.

This file proves a reduction. It does not assert that any external
search log is a proof of its premises.
-/

namespace BreakerFirst

abbrev Cells := Nat → Prop

def empty : Cells := fun _ => False
def allMoves : Cells := fun _ => True
def single (x : Nat) : Cells := fun i => i = x
def add (m : Cells) (x : Nat) : Cells := fun i => m i ∨ i = x

def Free (n : Nat) (m b : Cells) (x : Nat) : Prop :=
  x < n ∧ ¬m x ∧ ¬b x

def Hit (n : Nat) (m : Cells) : Prop :=
  ∃ a d : Nat, 0 < d ∧ a + 4*d < n ∧
    m a ∧ m (a+d) ∧ m (a+2*d) ∧ m (a+3*d) ∧ m (a+4*d)

inductive Win (n : Nat) : Cells → Cells → Cells → Prop where
  | won {m b allow : Cells} (h : Hit n m) : Win n m b allow
  | finish {m b allow : Cells} {x : Nat}
      (ok : allow x) (free : Free n m b x)
      (hit : Hit n (add m x)) : Win n m b allow
  | step {m b allow : Cells} {x : Nat}
      (ok : allow x) (free : Free n m b x)
      (existsReply : ∃ y, Free n (add m x) b y)
      (replies : ∀ y, Free n (add m x) b y →
         Win n (add m x) (add b y) allMoves) : Win n m b allow

def Opening (n b : Nat) : Prop := Win n empty (single b) allMoves
def Reply (n b x : Nat) : Prop := Win n empty (single b) (single x)

def BF (n : Nat) : Prop := 0 < n ∧ ∀ b, b < n → Opening n b
def Threshold (t : Nat) : Prop := ∀ n, BF n ↔ t ≤ n

/-- A board embedding preserves distinct cells and completed progressions.
The same strategy also works with fewer occupied Breaker cells. -/
structure Emb (n N : Nat) (f : Nat → Nat) : Prop where
  bound : ∀ i, i < n → f i < N
  inj : ∀ i j, i < n → j < n → f i = f j → i = j
  hit : ∀ (m M : Cells), (∀ i, i < n → m i → M (f i)) → Hit n m → Hit N M

theorem idEmb {n N : Nat} (h : n ≤ N) : Emb n N (fun i => i) where
  bound := by intro i hi; omega
  inj := by intro i j _ _ eq; exact eq
  hit := by
    rintro m M hm ⟨a,d,hd,he,h0,h1,h2,h3,h4⟩
    exact ⟨a,d,hd,by omega,hm _ (by omega) h0,hm _ (by omega) h1,
      hm _ (by omega) h2,hm _ (by omega) h3,hm _ he h4⟩

def flip (n i : Nat) : Nat := n - 1 - i

theorem flipEmb (n : Nat) : Emb n n (flip n) where
  bound := by intro i hi; unfold flip; omega
  inj := by intro i j hi hj eq; unfold flip at eq; omega
  hit := by
    rintro m M hm ⟨a,d,hd,he,h0,h1,h2,h3,h4⟩
    refine ⟨flip n (a+4*d),d,hd,by unfold flip; omega,hm _ he h4,?_,?_,?_,?_⟩
    · rw [show flip n (a+4*d) + d = flip n (a+3*d) by unfold flip; omega]
      exact hm _ (by omega) h3
    · rw [show flip n (a+4*d) + 2*d = flip n (a+2*d) by unfold flip; omega]
      exact hm _ (by omega) h2
    · rw [show flip n (a+4*d) + 3*d = flip n (a+d) by unfold flip; omega]
      exact hm _ (by omega) h1
    · rw [show flip n (a+4*d) + 4*d = flip n a by unfold flip; omega]
      exact hm _ (by omega) h0

variable {n N : Nat} {f : Nat → Nat} {m b allow M B A : Cells}

/-- A legal target reply inside the old free board has to be copied.
For every other target reply, the source can simulate any legal reply. -/
private theorem mimic (e : Emb n N f)
    (hm : ∀ i, i < n → (m i ↔ M (f i)))
    (hb : ∀ i, i < n → B (f i) → b i)
    (existsReply : ∃ y, Free n m b y)
    {Y : Nat} (hy : Free N M B Y) :
    ∃ y, Free n m b y ∧ ∀ i, i < n → add B Y (f i) → add b y i := by
  by_cases h : ∃ j, j < n ∧ f j = Y ∧ ¬b j
  · obtain ⟨j,hj,eq,nb⟩ := h
    have nm : ¬m j := by
      intro h'
      exact hy.2.1 (eq ▸ (hm j hj).mp h')
    refine ⟨j,⟨hj,nm,nb⟩,?_⟩
    rintro i hi (hB | hY)
    · exact Or.inl (hb i hi hB)
    · exact Or.inr (e.inj i j hi hj (hY.trans eq.symm))
  · obtain ⟨j,hj⟩ := existsReply
    refine ⟨j,hj,?_⟩
    rintro i hi (hB | hY)
    · exact Or.inl (hb i hi hB)
    · by_cases bi : b i
      · exact Or.inl bi
      · exact False.elim (h ⟨i,hi,hY,bi⟩)

private theorem mapFree (e : Emb n N f)
    (hm : ∀ i, i < n → (m i ↔ M (f i)))
    (hb : ∀ i, i < n → B (f i) → b i)
    {i : Nat} (h : Free n m b i) : Free N M B (f i) :=
  ⟨e.bound _ h.1,fun g => h.2.1 ((hm _ h.1).mpr g),
    fun g => h.2.2 (hb _ h.1 g)⟩

private theorem mapAdd (e : Emb n N f)
    (hm : ∀ i, i < n → (m i ↔ M (f i))) {x : Nat} (hx : x < n) :
    ∀ i, i < n → (add m x i ↔ add M (f x) (f i)) := by
  intro i hi
  exact or_congr (hm i hi) ⟨congrArg f,e.inj i x hi hx⟩

theorem transfer (e : Emb n N f) (w : Win n m b allow)
    (hm : ∀ i, i < n → (m i ↔ M (f i)))
    (hb : ∀ i, i < n → B (f i) → b i)
    (ha : ∀ i, i < n → allow i → A (f i)) :
    Win N M B A := by
  induction w generalizing M B A with
  | won h => exact .won (e.hit _ _ (fun i hi => (hm i hi).mp) h)
  | @finish m b allow x ok free hit =>
    exact .finish (ha x free.1 ok) (mapFree e hm hb free)
      (e.hit _ _ (fun i hi => (mapAdd e hm free.1 i hi).mp) hit)
  | @step m b allow x ok free existsReply replies ih =>
    have hm' := mapAdd e hm free.1
    refine .step (ha x free.1 ok) (mapFree e hm hb free) ?_ ?_
    · obtain ⟨j,hj⟩ := existsReply
      exact ⟨f j,mapFree e hm' hb hj⟩
    · intro Y hY
      obtain ⟨j,hj,hb'⟩ := mimic e hm' hb existsReply hY
      exact ih j hj hm' hb' (fun _ _ _ => True.intro)

theorem monotone (h : n ≤ N) (w : BF n) : BF N := by
  have hn := w.1
  refine ⟨by omega,?_⟩
  intro B _
  let b := if B < n then B else 0
  have hb : b < n := by unfold b; split <;> omega
  refine transfer (idEmb h) (w.2 b hb) (fun _ _ => Iff.rfl) ?_
    (fun _ _ g => g)
  intro i hi hiB
  change i = B at hiB
  change i = b
  unfold b
  split <;> omega

/-- One failed opening at `n` and all opening wins at `n+1` suffice. -/
theorem adjacent {b : Nat} (hb : b < n) (loss : ¬Opening n b)
    (wins : ∀ j, j < n+1 → Opening (n+1) j) : Threshold (n+1) := by
  intro t
  constructor
  · intro w
    by_cases ht : t ≤ n
    · exact False.elim (loss ((monotone ht w).2 b hb))
    · omega
  · intro ht
    exact monotone ht ⟨by omega,wins⟩

theorem reflectOpening {b : Nat} (hb : b < n) (w : Opening n b) :
    Opening n (flip n b) := by
  refine transfer (flipEmb n) w (fun _ _ => Iff.rfl) ?_ (fun _ _ g => g)
  intro i hi eq
  exact (flipEmb n).inj i b hi hb eq

theorem reflectReply {b x : Nat} (hb : b < n) (w : Reply n b x) :
    Reply n (flip n b) (flip n x) := by
  refine transfer (flipEmb n) w (fun _ _ => Iff.rfl) ?_ ?_
  · intro i hi eq
    exact (flipEmb n).inj i b hi hb eq
  · intro i _ eq
    exact congrArg (flip n) (show i = x from eq)

theorem extractReply {b : Nat} (w : Opening n b) :
    ∃ x, x < n ∧ x ≠ b ∧ Reply n b x := by
  cases w with
  | won h =>
    obtain ⟨_,_,_,_,p,_⟩ := h
    exact False.elim p
  | finish _ legal hit =>
    exact ⟨_,legal.1,legal.2.2,Win.finish (Eq.refl _) legal hit⟩
  | step _ legal e rs =>
    exact ⟨_,legal.1,legal.2.2,Win.step (Eq.refl _) legal e rs⟩

/-- The exact two groups of semantic premises for the 31/32 boundary.
Both coordinates are zero-based. These are game statements, not booleans
reported by a solver. -/
theorem boundary32
    (lower : ∀ x, x < 15 → ¬Reply 31 15 x)
    (upper : ∀ b, b < 16 → Opening 32 b) :
    Threshold 32 := by
  apply adjacent (n := 31) (b := 15) (by decide)
  · intro w
    obtain ⟨x,hx,ne,r⟩ := extractReply w
    by_cases h : x < 15
    · exact lower x h r
    · exact lower (flip 31 x) (by unfold flip; omega)
        (reflectReply (by decide) r)
  · intro b hb
    by_cases h : b < 16
    · exact upper b h
    · have he : flip 32 (flip 32 b) = b := by unfold flip; omega
      have w := reflectOpening (n := 32) (b := flip 32 b)
        (by unfold flip; omega) (upper _ (by unfold flip; omega))
      rwa [he] at w

#print axioms transfer
#print axioms monotone
#print axioms adjacent
#print axioms boundary32

end BreakerFirst
