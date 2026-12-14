module

public import VCSimpler.FO.AuxiliaryStable

/-! # Representatives of survivors at level one

Use index i for level i+1. The partial maps need not be injective
outside light blocks. We distinguish a run from the point it represents:
two runs become equal as soon as they meet. -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open FirstOrder FirstOrder.Language Finset

variable {M : Type} [lang.Structure M] [DecidableEq M]
  {p : ℕ → M} {a b : ℕ → Finset M} {i j : ℕ}

def Onto (l : Laws M) : Prop :=
  ∀ (n : ℕ) [NeZero n] (z : M), Node n z →
    ∀ y, MapClause.Listed (n+1) y (l.order.value 1) → ∃ x, DefinedTransfer n z x y

def Follows (p : ℕ → M) (a : ℕ → Finset M) (i : ℕ) :=
  ∀ j ≥ i, Moves (j+1) (p (j+1)) (a j) (a (j+1))

theorem Follows.tail (h : Follows p a i) (ij : i ≤ j) : Follows p a j :=
  fun _ le => h _ (ij.trans le)

variable (l : Laws M)

include l in
theorem Follows.agree (ha : Follows p a i) (hb : Follows p b i) (eq : a i = b i)
    (ij : i ≤ j) : a j = b j := by
  induction j, ij using Nat.le_induction with
  | base => exact eq
  | succ j le ih =>
    exact Moves.unique l (ha j le) (ih.symm ▸ hb j le)

theorem Follows.listed (ha : Follows p a i) :
    ∃ x, MapClause.Listed (i+1) x (l.order.value 1) ∧ univ.image x = a i := by
  obtain ⟨x,_,d,e,_⟩ := ha i le_rfl
  exact ⟨x,source l d,e⟩

theorem Follows.pullback (onto : Onto l) (path : MarkedPath p) (ha : Follows p a (i+1)) :
    ∃ b, Follows p b i ∧ ∀ j ≥ i+1, b j = a j := by
  obtain ⟨y,hy,eq⟩ := ha.listed l
  obtain ⟨x,move⟩ := onto (i+1) _ (l.marks.typed _ _ (path.marked _)) y hy
  let b := Function.update a i (univ.image x)
  have kept (j) (h : i+1 ≤ j) : b j = a j := Function.update_of_ne (by omega) _ _
  refine ⟨b,?_,kept⟩
  intro j ge
  rcases ge.eq_or_lt with rfl | lt
  · rw [kept _ le_rfl]
    exact ⟨x,y,move,by simp [b],eq⟩
  · rw [kept _ lt,kept _ (Nat.le_succ_of_le lt)]
    exact ha _ lt

/-- Pull back only the finite part below the starting edge. -/
theorem Follows.from_one (onto : Onto l) (path : MarkedPath p) (ha : Follows p a i) :
    ∃ b, Follows p b 0 ∧ ∀ j ≥ i, b j = a j := by
  induction i generalizing a with
  | zero => exact ⟨a,ha,fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨b,hb,ba⟩ := ha.pullback l onto path
    obtain ⟨c,hc,cb⟩ := ih hb
    exact ⟨c,hc,fun j ge => (cb _ (le_trans (Nat.le_succ i) ge)).trans (ba j ge)⟩

structure Run (p : ℕ → M) where
  edge : ℕ → Finset M
  follows : Follows p edge 0

namespace Run

include l in
theorem singleton (r : Run p) : ∃ x, Vertex 0 x ∧ r.edge 0 = {x} := by
  obtain ⟨a,ha,e⟩ := r.follows.listed l
  let j : Fin (width 1) := ⟨0,by decide⟩
  have eq (k : Fin (width 1)) : k = j := by
    change Fin 1 at k
    exact Subsingleton.elim (α := Fin 1) k j
  refine ⟨a j,ha.2.1 j,?_⟩
  rw [← e]
  ext x
  simp only [mem_image,mem_univ,true_and,mem_singleton]
  exact ⟨fun ⟨k,h⟩ => h.symm.trans (congrArg a (eq k)),fun h => ⟨j,h.symm⟩⟩

include l in
theorem ext {r s : Run p} (eq : r.edge 0 = s.edge 0) : r = s := by
  have e : r.edge = s.edge := funext fun j => r.follows.agree l s.follows eq (Nat.zero_le j)
  cases r
  cases s
  congr

def meet (r s : Run p) : Prop := ∃ i, r.edge i = s.edge i

include l in
theorem permanent {r s : Run p} (h : r.meet s) :
    ∃ i, ∀ j ≥ i, r.edge j = s.edge j := by
  obtain ⟨i,eq⟩ := h
  exact ⟨i, fun j ge => (r.follows.tail (Nat.zero_le i)).agree l
    (s.follows.tail (Nat.zero_le i)) eq ge⟩

def eventual (l : Laws M) (p : ℕ → M) : Setoid (Run p) where
  r := meet
  iseqv := by
    refine ⟨fun _ => ⟨0,rfl⟩,fun ⟨i,h⟩ => ⟨i,h.symm⟩,?_⟩
    intro a b c h k
    obtain ⟨i,hi⟩ := permanent l h
    obtain ⟨j,hj⟩ := permanent l k
    exact ⟨max i j,(hi _ (le_max_left _ _)).trans (hj _ (le_max_right _ _))⟩

end Run

abbrev Point (l : Laws M) (p : ℕ → M) := Quotient (Run.eventual l p)

instance countablePoints [Countable M] : Countable (Point l p) := by
  have : Countable (Run p) := Function.Injective.countable (f := fun r : Run p => r.edge 0)
    fun _ _ h => Run.ext l h
  infer_instance

/-- Scheduling only the singletons of level one suffices, even if the
first representative given to us appears at an arbitrarily high level. -/
theorem schedule (onto : Onto l) (path : MarkedPath p)
    (B : ℕ → Finset (Finset M))
    (carry : ∀ j A D, A ∈ B j → Moves (j+1) (p (j+1)) A D → D ∈ B (j+1))
    (visit : ∀ x, Vertex 0 x → ∀ r : Run p, r.edge 0 = {x} → ∃ j, r.edge j ∈ B j)
    (ha : Follows p a i) : ∃ j ≥ i, a j ∈ B j := by
  obtain ⟨b,hb,eq⟩ := ha.from_one l onto path
  let r : Run p := ⟨b,hb⟩
  obtain ⟨x,hx,one⟩ := r.singleton l
  obtain ⟨k,hk⟩ := visit x hx r one
  have stays (m : ℕ) (le : k ≤ m) : r.edge m ∈ B m := by
    induction m, le using Nat.le_induction with
    | base => exact hk
    | succ m _ ih => exact carry m _ _ ih (r.follows m (Nat.zero_le _))
  refine ⟨max i k,le_max_left _ _,?_⟩
  rw [← eq _ (le_max_left _ _)]
  exact stays _ (le_max_right _ _)

end VCSimpler.FO.Auxiliary.Survival
