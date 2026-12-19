module

public import VCSimpler.FO.InitialCutLevels

/-! # Locality of auxiliary atoms

Order elements can participate at every height. A node or vertex in a true
instance of a symbol of height h lies at index h-1 or h-2 (zero based).
This includes the repeated node representing an undefined transport.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.InitialCut

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure UnsignedCode

variable {M : Type} [lang.Structure M] {i j : ℕ} {x : M}

def At (i : ℕ) (x : M) := Node i x ∨ Vertex i x

theorem At.unique (a : At i x) (b : At j x) (A : Laws M) : i = j := by
  by_contra ne
  rcases a with n|v <;> rcases b with n'|v'
  · exact A.order.disjoint (.nodes i) (.nodes j) (by simpa using ne) x n n'
  · exact A.order.disjoint (.nodes i) (.vertices j) (by simp) x n v'
  · exact A.order.disjoint (.vertices i) (.nodes j) (by simp) x v n'
  · exact A.order.disjoint (.vertices i) (.vertices j) (by simpa using ne) x v v'

theorem At.not_order (a : At i x) (A : Laws M) : ¬ InOrder x := by
  rcases a with n|v
  · exact A.order.disjoint (.nodes i) .order (by simp) x n
  · exact A.order.disjoint (.vertices i) .order (by simp) x v

theorem At.retained (a : At i x) (lt : i < j) : Retained j x :=
  .inr (a.imp (fun n => ⟨i,lt,n⟩) (fun v => ⟨i,lt,v⟩))

/-- Points without a level are visible in every interval. -/
def Band (l r : ℕ) (x : M) := ∀ i, At i x → l ≤ i+r ∧ i ≤ l+r

theorem band_some (A : Laws M) (x : M) (r : ℕ) : ∃ l, Band l r x := by
  by_cases h : ∃ i, At i x
  · obtain ⟨i,hi⟩ := h
    exact ⟨i,fun j hj => by rw [hi.unique hj A]; omega⟩
  exact ⟨0,fun i hi => (h ⟨i,hi⟩).elim⟩

private def LocalAt (M : Type) [lang.Structure M] (l : ℕ) {k : ℕ}
    (s : lang.Relations k) : Prop :=
  ∀ t : Fin k → M, RelMap s t → ∀ j, Band l 2 (t j)

private theorem unary {l : ℕ} (s : lang.Relations 1)
    (ty : ∀ x : M, RelMap s ![x] → Band l 2 x) : LocalAt M l s := by
  intro t ht i
  rw [show t = ![t 0] by funext j; fin_cases j; rfl] at ht
  rw [Subsingleton.elim i 0]
  exact ty _ ht

variable (A : Laws M)
include A

private theorem ord {l : ℕ} (o : InOrder x) : Band l 2 x :=
  fun _ a => (a.not_order A o).elim

private theorem here {l : ℕ} (a : At i x) (lo : i ≤ l) (hi : l ≤ i+2) : Band l 2 x := by
  intro j b
  rw [← a.unique b A]
  omega

private theorem sim (i : ℕ) : LocalAt M (i+1) (similaritySymbol i) := by
  intro t ht j
  rw [show t = ![t 0,t 1,t 2] by funext k; fin_cases k <;> rfl] at ht
  have ty := A.nodes.similarity_typed i (t 0) (t 1) (t 2) ht
  fin_cases j
  · exact here A (i := i) (.inl ty.1) (by omega) (by omega)
  · exact here A (i := i) (.inl ty.2.1) (by omega) (by omega)
  · exact ord A ty.2.2.2

private theorem wt (i : ℕ) : LocalAt M (i+1) (weightSymbol i) := by
  intro t ht j
  rw [show t = ![t 0,t 1,t 2] by funext k; fin_cases k <;> rfl] at ht
  have ty := A.weights.typed i (t 0) (t 1) (t 2) ht
  fin_cases j
  · exact here A (i := i) (.inr ty.1) (by omega) (by omega)
  · exact here A (i := i) (.inr ty.2.1) (by omega) (by omega)
  · exact ord A ty.2.2.2

private theorem table (n : ℕ) [NeZero n] : LocalAt M n (ForRule.tableSymbol .factorial n) := by
  intro t ht j
  have ty := A.typing.raw (n := n) t ht
  induction j using Fin.addCases with
  | left j =>
    obtain ⟨⟨r,k⟩,rfl⟩ := finProdFinEquiv.surjective j
    exact here A (i := n-1) (.inr (ty.vertex r k)) (by omega) (by omega)
  | right j =>
    fin_cases j
    · obtain ⟨i,_,_,th⟩ := ty.grade
      exact ord A (A.order.threshold_mem i _ th)
    · obtain ⟨i,_,_,th⟩ := ty.entry
      exact ord A (A.order.threshold_mem i _ th)

private theorem transport (n : ℕ) [NeZero n] : LocalAt M (n+1) (transferSymbol n) := by
  intro t ht j
  obtain ⟨z,a,y,_,rfl,nz,_,input,out⟩ := (A.maps n).raw_typed _ ht
  have rz : Band (n+1) 2 z := here A (i := n) (.inl nz) (by omega) (by omega)
  unfold transferPack
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact rz
    | right j =>
      rw [Fin.append_right]
      exact here A (i := n-1) (.inr (input.2.1 j)) (by omega) (by omega)
  | right j =>
    rw [Fin.append_right]
    rcases out with rfl | o
    · exact rz
    · exact here A (i := n) (.inr (o.2.1 j)) (by omega) (by omega)

/-- A single interval of radius two suffices for any auxiliary atom, independently of arity. -/
theorem band_of_rel {k : ℕ} (s : lang.Relations k) (t : Fin k → M) (ht : RelMap s t) :
    ∀ j, Band s.val.1 2 (t j) := by
  suffices LocalAt M s.val.1 s from this t ht
  clear t ht
  have c (i) : LocalAt M i (thresholdSymbol i) :=
    unary _ fun x h => ord A (A.order.threshold_mem i x h)
  have nd (i) : LocalAt M (i+1) (SortTag.nodes i).symbol :=
    unary _ fun _ h => here A (i := i) (.inl h) (by omega) (by omega)
  have v (i) : LocalAt M (i+1) (SortTag.vertices i).symbol :=
    unary _ fun _ h => here A (i := i) (.inr h) (by omega) (by omega)
  have m (i) : LocalAt M (i+1) (markSymbol i) :=
    unary _ fun x h => here A (i := i) (.inl (A.marks.typed i x h)) (by omega) (by omega)
  have lt : LocalAt M 0 ltSymbol := by
    intro t ht j
    rw [show t = ![t 0,t 1] by funext i; fin_cases i <;> rfl] at ht
    have ty := A.order.typed (t 0) (t 1) ht
    fin_cases j
    · exact ord A ty.1
    · exact ord A ty.2
  have par (i : ℕ) : LocalAt M (i+2) (parentSymbol i) := by
    intro t ht j
    rw [show t = ![t 0,t 1] by funext k; fin_cases k <;> rfl] at ht
    have ty := A.nodes.parent_typed i (t 0) (t 1) ht
    fin_cases j
    · exact here A (i := i+1) (.inl ty.1) (by omega) (by omega)
    · exact here A (i := i) (.inl ty.2) (by omega) (by omega)
  rcases s with ⟨⟨i,r⟩,rfl⟩
  match i,r with
  | 0,.order => exact unary SortTag.order.symbol fun _ h => ord A h
  | 0,.lt => exact lt
  | 0,.initial => exact c 0
  | 1,.constant => exact c 1
  | 1,.nodes => exact nd 0
  | 1,.vertices => exact v 0
  | 1,.marked => exact m 0
  | 1,.similarity => exact sim A 0
  | 1,.weight => exact wt A 0
  | 1,.table => exact table A 1
  | i+2,.inl .constant => exact c (i+2)
  | i+2,.inl .nodes => exact nd (i+1)
  | i+2,.inl .vertices => exact v (i+1)
  | i+2,.inl .marked => exact m (i+1)
  | i+2,.inl .similarity => exact sim A (i+1)
  | i+2,.inl .weight => exact wt A (i+1)
  | i+2,.inl .table => exact table A (i+2)
  | i+2,.inr .parent => exact par i
  | i+2,.inr .transport => exact transport A (i+1)

end VCSimpler.FO.Auxiliary.InitialCut
