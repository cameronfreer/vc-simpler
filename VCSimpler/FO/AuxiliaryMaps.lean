module

public import VCSimpler.FO.AuxiliaryTables

/-! # Basic transport clauses of S4

The mathematical source level n starts at one. The node choosing the map
belongs to Node n, and its repeated tuple records an undefined value.
The block and weight conditions are separate.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure UnsignedCode

variable {α M : Type} [lang.Structure M]

/-- The stock transition from mathematical level n to level n+1. -/
def transferSymbol (n : ℕ) [NeZero n] : lang.Relations (1 + width n + width (n+1)) := by
  have hn := NeZero.ne n
  match n with
  | 0 => exact (hn rfl).elim
  | k+1 => exact ForRule.transportSymbol .factorial k

def transferPack (n : ℕ) (z : α) (a : Fin (width n) → α) (y : Fin (width (n+1)) → α) :
    Fin (1 + width n + width (n+1)) → α :=
  Fin.append (Fin.append (fun _ : Fin 1 => z) a) y

/-- Every tuple in the relation is tested by a packed instance. -/
theorem exists_transferPack (n : ℕ) (v : Fin (1 + width n + width (n+1)) → α) :
    ∃ z a y, transferPack n z a y = v := by
  let p := fun i => v (Fin.castAdd (width (n+1)) i)
  refine ⟨p (Fin.castAdd (width n) (0 : Fin 1)), fun i => p (Fin.natAdd 1 i),
    fun i => v (Fin.natAdd (1 + width n) i), ?_⟩
  have h : (fun _ : Fin 1 => p (Fin.castAdd (width n) (0 : Fin 1))) =
      fun i : Fin 1 => p (Fin.castAdd (width n) i) := by
    funext i
    rw [Subsingleton.elim i 0]
  rw [transferPack, h, Fin.append_castAdd_natAdd]
  exact Fin.append_castAdd_natAdd

def transfer (n : ℕ) [NeZero n] (z : M) (a : Fin (width n) → M) (y : Fin (width (n+1)) → M) :=
  RelMap (transferSymbol n) (transferPack n z a y)

namespace MapClause

variable (n : ℕ) [NeZero n]

/-- The positive diagonal test, used with a witness for the singleton t₁. -/
def EdgeAt (a : Fin (width n) → M) (t : M) := Row n (fun _ => a) t t

def Listed (a : Fin (width n) → M) (t : M) :=
  EdgeAt n a t ∧ (∀ i, Vertex (n-1) (a i)) ∧ Function.Injective a

def Typed (z : M) (a : Fin (width n) → M) (y : Fin (width (n+1)) → M) (t : M) :=
  Node n z ∧ Threshold 1 t ∧ Listed n a t ∧ (y = (fun _ => z) ∨ Listed (n+1) y t)

def Active (z : M) (a : Fin (width n) → M) (t : M) :=
  Node n z ∧ Threshold 1 t ∧ EdgeAt n a t

end MapClause

/-- Permuting either list preserves the relation, so uniqueness for a fixed
input listing also gives uniqueness for the underlying edge. -/
structure MapLaws (n : ℕ) [NeZero n] (M : Type) [lang.Structure M] : Prop where
  typed : ∀ (z : M) a y, transfer n z a y → ∃ t, MapClause.Typed n z a y t
  perm : ∀ (z : M) a y, transfer n z a y →
    ∀ (σ : Equiv.Perm (Fin (width n))) (τ : Equiv.Perm (Fin (width (n+1)))),
      transfer n z (a ∘ σ) (y ∘ τ)
  unique : ∀ (z : M) a y y', transfer n z a y → transfer n z a y' →
    ∃ τ : Equiv.Perm (Fin (width (n+1))), y' = y ∘ τ
  total : ∀ (z : M) a t, MapClause.Active n z a t → ∃ y, transfer n z a y

namespace MapLaws

variable {n : ℕ} [NeZero n] (h : MapLaws n M) {z t : M} {a : Fin (width n) → M}
  {y : Fin (width (n+1)) → M}

include h

/-- No untyped instance can occur, even on the raw relation symbol. -/
theorem raw_typed (v : Fin (1 + width n + width (n+1)) → M)
    (hv : RelMap (transferSymbol n) v) :
    ∃ z a y t, transferPack n z a y = v ∧ MapClause.Typed n z a y t := by
  obtain ⟨z, a, y, rfl⟩ := exists_transferPack n v
  obtain ⟨t, ht⟩ := h.typed z a y hv
  exact ⟨z, a, y, t, rfl, ht⟩

/-- Every ordering of the input has exactly the reorderings of this output. -/
theorem transfer_iff (hy : transfer n z a y) (σ : Equiv.Perm (Fin (width n)))
    (y' : Fin (width (n+1)) → M) :
    transfer n z (a ∘ σ) y' ↔ ∃ τ : Equiv.Perm (Fin (width (n+1))), y' = y ∘ τ := by
  have hσ : transfer n z (a ∘ σ) y := h.perm z a y hy σ (Equiv.refl _)
  refine ⟨h.unique _ _ _ _ hσ, ?_⟩
  rintro ⟨τ, rfl⟩
  exact h.perm z a y hy σ τ

/-- On an active input the repeated node occurs exactly when no listed
output edge occurs. The singleton axiom identifies the two witnesses for t₁. -/
theorem undefined_iff (ord : OrderLaws M) (ha : MapClause.Active n z a t) :
    transfer n z a (fun _ => z) ↔
      ¬ ∃ y, transfer n z a y ∧ MapClause.Listed (n+1) y t := by
  constructor
  · rintro hu ⟨y, hy, he⟩
    obtain ⟨τ, rfl⟩ := h.unique _ _ _ _ hu hy
    let i : Fin (width (n+1)) := ⟨0, Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)⟩
    exact ord.disjoint (.nodes n) (.vertices n) (by simp) z ha.1 (he.2.1 i)
  · intro none
    obtain ⟨y, hy⟩ := h.total _ _ _ ha
    obtain ⟨u, _, hu, _, out⟩ := h.typed _ _ _ hy
    rcases out with rfl | he
    · exact hy
    · have eq := (ord.singleton 1).unique hu ha.2.1
      exact (none ⟨y, hy, eq ▸ he⟩).elim

end MapLaws

namespace MapClause

variable (n : ℕ) [NeZero n]

def atom (z : α) (a : Fin (width n) → α) (y : Fin (width (n+1)) → α) : lang.Formula α :=
  (transferSymbol n).formula fun i => .var (transferPack n z a y i)

def edge (a : Fin (width n) → α) (t : α) : lang.Formula α :=
  (ForRule.tableSymbol .factorial n).formula fun i =>
    .var (ForRule.pack .factorial (n := n) (fun _ => a) t t i)

omit [lang.Structure M] in
private theorem comp_append {k l : ℕ} (w : α → M) (a : Fin k → α) (b : Fin l → α) :
    w ∘ Fin.append a b = Fin.append (w ∘ a) (w ∘ b) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem realize_atom (w : α → M) (z : α) (a : Fin (width n) → α)
    (y : Fin (width (n+1)) → α) :
    (atom n z a y).Realize w ↔ transfer n (w z) (w ∘ a) (w ∘ y) := by
  change RelMap (transferSymbol n) (w ∘ transferPack n z a y) ↔ _
  rw [transfer, transferPack, comp_append, comp_append]
  rfl

theorem realize_edge (w : α → M) (a : Fin (width n) → α) (t : α) :
    (edge n a t).Realize w ↔ EdgeAt n (w ∘ a) (w t) := by
  change RelMap _ (w ∘ ForRule.pack .factorial (n := n) (fun _ => a) t t) ↔ _
  unfold EdgeAt Row ForRule.pack
  simp only [comp_append, ite_self]
  rfl

def unary (r : lang.Relations 1) (x : α) : lang.Formula α :=
  r.formula₁ (.var x)

noncomputable def same {k : ℕ} (a b : Fin k → α) : lang.Formula α :=
  Formula.iInf fun i => Term.equal (.var (a i)) (.var (b i))

theorem realize_same {k : ℕ} (w : α → M) (a b : Fin k → α) :
    (same a b).Realize w ↔ w ∘ a = w ∘ b := by
  simp only [same, Formula.realize_iInf, Formula.realize_equal, Term.realize_var,
    funext_iff, Function.comp_apply]

noncomputable def distinct {k : ℕ} (a : Fin k → α) : lang.Formula α :=
  Formula.iInf fun i => Formula.iInf fun j : {j // j ≠ i} =>
    (Term.equal (.var (a j)) (.var (a i))).not

theorem realize_distinct {k : ℕ} (w : α → M) (a : Fin k → α) :
    (distinct a).Realize w ↔ Function.Injective (w ∘ a) := by
  simp only [distinct, Formula.realize_iInf, Formula.realize_not, Formula.realize_equal,
    Term.realize_var]
  exact ⟨fun h i j e => Classical.byContradiction fun ne => h j ⟨i, ne⟩ e,
    fun h _ j e => j.property (h e)⟩

noncomputable def listed (a : Fin (width n) → α) (t : α) : lang.Formula α :=
  edge n a t ⊓ ((Formula.iInf fun i => unary (SortTag.vertices (n-1)).symbol (a i)) ⊓ distinct a)

theorem realize_listed (w : α → M) (a : Fin (width n) → α) (t : α) :
    (listed n a t).Realize w ↔ Listed n (w ∘ a) (w t) := by
  simp only [listed, Formula.realize_inf, realize_edge, Formula.realize_iInf, unary,
    Formula.realize_rel₁, Term.realize_var, realize_distinct]
  rfl

/-- Check a recorded tuple against the threshold and every reordering.
The second candidate output tests uniqueness up to permutation. -/
noncomputable def checkMatrix (z : α) (a : Fin (width n) → α)
    (y y' : Fin (width (n+1)) → α) (t : α) : lang.Formula α :=
  let typed := unary (SortTag.nodes n).symbol z ⊓ (unary (thresholdSymbol 1) t ⊓
    (listed n a t ⊓ (same y (fun _ => z) ⊔ listed (n+1) y t)))
  let orders := Formula.iInf fun σ : Equiv.Perm (Fin (width n)) =>
    Formula.iInf fun τ : Equiv.Perm (Fin (width (n+1))) => atom n z (a ∘ σ) (y ∘ τ)
  let unique := (atom n z a y').imp (Formula.iSup fun τ : Equiv.Perm (Fin (width (n+1))) =>
    same y' (y ∘ τ))
  (atom n z a y).imp (typed ⊓ (orders ⊓ unique))

def Check (z : M) (a : Fin (width n) → M) (y y' : Fin (width (n+1)) → M) (t : M) :=
  transfer n z a y → Typed n z a y t ∧
    (∀ (σ : Equiv.Perm (Fin (width n))) (τ : Equiv.Perm (Fin (width (n+1)))),
      transfer n z (a ∘ σ) (y ∘ τ)) ∧
    (transfer n z a y' → ∃ τ : Equiv.Perm (Fin (width (n+1))), y' = y ∘ τ)

theorem realize_checkMatrix (w : α → M) (z : α) (a : Fin (width n) → α)
    (y y' : Fin (width (n+1)) → α) (t : α) :
    (checkMatrix n z a y y' t).Realize w ↔ Check n (w z) (w ∘ a) (w ∘ y) (w ∘ y') (w t) := by
  simp only [checkMatrix, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_iInf, Formula.realize_iSup, realize_atom, unary, Formula.realize_rel₁,
    Term.realize_var, realize_listed, realize_same]
  rfl

def supplyMatrix (z : α) (a : Fin (width n) → α) (t : α)
    (y : Fin (width (n+1)) → α) : lang.Formula α :=
  (unary (SortTag.nodes n).symbol z ⊓ (unary (thresholdSymbol 1) t ⊓ edge n a t)).imp
    (atom n z a y)

theorem realize_supplyMatrix (w : α → M) (z : α) (a : Fin (width n) → α) (t : α)
    (y : Fin (width (n+1)) → α) :
    (supplyMatrix n z a t y).Realize w ↔
      (Active n (w z) (w ∘ a) (w t) → transfer n (w z) (w ∘ a) (w ∘ y)) := by
  simp only [supplyMatrix, Formula.realize_imp, Formula.realize_inf, unary, Formula.realize_rel₁,
    Term.realize_var, realize_edge, realize_atom]
  rfl

abbrev CheckVars (n : ℕ) :=
  Unit ⊕ Fin (width n) ⊕ Fin (width (n+1)) ⊕ Fin (width (n+1))

abbrev SupplyVars (n : ℕ) := Unit ⊕ Fin (width n) ⊕ Unit

/-- A true entry must have a witness for t₁ even before the order axioms
are imposed. The output used to check uniqueness is universally quantified. -/
noncomputable def check : lang.Sentence :=
  Formula.iAlls (CheckVars n) (Formula.iExs Unit
    (checkMatrix n (.inl (.inr (.inl ())))
      (fun i => .inl (.inr (.inr (.inl i))))
      (fun i => .inl (.inr (.inr (.inr (.inl i)))))
      (fun i => .inl (.inr (.inr (.inr (.inr i))))) (.inr ())))

noncomputable def supply : lang.Sentence :=
  Formula.iAlls (SupplyVars n) (Formula.iExs (Fin (width (n+1)))
    (supplyMatrix n (.inl (.inr (.inl ())))
      (fun i => .inl (.inr (.inr (.inl i)))) (.inl (.inr (.inr (.inr ())))) Sum.inr))

theorem realize_check (M : Type) [lang.Structure M] :
    M ⊨ check n ↔ ∀ (z : M) a y y', ∃ t, Check n z a y y' t := by
  simp only [check, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    realize_checkMatrix]
  constructor
  · intro h z a y y'
    obtain ⟨u, hu⟩ := h (Sum.elim (fun _ => z) (Sum.elim a (Sum.elim y y')))
    exact ⟨u (), hu⟩
  · intro h w
    obtain ⟨t, ht⟩ := h (w (.inl ())) (fun i => w (.inr (.inl i)))
      (fun i => w (.inr (.inr (.inl i)))) (fun i => w (.inr (.inr (.inr i))))
    exact ⟨fun _ => t, ht⟩

theorem realize_supply (M : Type) [lang.Structure M] :
    M ⊨ supply n ↔ ∀ (z : M) a t, Active n z a t → ∃ y, transfer n z a y := by
  simp only [supply, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    realize_supplyMatrix]
  constructor
  · intro h z a t ha
    obtain ⟨y, hy⟩ := h (Sum.elim (fun _ => z) (Sum.elim a (fun _ => t)))
    exact ⟨y, hy ha⟩
  · intro h w
    let z := w (.inl ())
    let a := fun i => w (.inr (.inl i))
    let t := w (.inr (.inr ()))
    by_cases ha : Active n z a t
    · obtain ⟨y, hy⟩ := h z a t ha
      exact ⟨y, fun _ => hy⟩
    · exact ⟨fun _ => z, fun h' => (ha h').elim⟩

noncomputable def theory : lang.Theory := {check n, supply n}

theorem model_iff (M : Type) [lang.Structure M] :
    M ⊨ theory n ↔ MapLaws n M := by
  simp only [Theory.model_iff, theory, Set.forall_mem_insert, Set.forall_mem_singleton,
    realize_check, realize_supply]
  constructor
  · rintro ⟨h, total⟩
    refine ⟨?_, ?_, ?_, total⟩
    · intro z a y hy
      obtain ⟨t, ht⟩ := h z a y y
      exact ⟨t, (ht hy).1⟩
    · intro z a y hy
      obtain ⟨_, ht⟩ := h z a y y
      exact (ht hy).2.1
    · intro z a y y' hy hy'
      obtain ⟨_, ht⟩ := h z a y y'
      exact (ht hy).2.2 hy'
  · intro h
    refine ⟨?_, h.total⟩
    intro z a y y'
    by_cases hy : transfer n z a y
    · obtain ⟨t, ht⟩ := h.typed z a y hy
      exact ⟨t, fun _ => ⟨ht, h.perm z a y hy, h.unique z a y y' hy⟩⟩
    · exact ⟨z, fun h' => (hy h').elim⟩

private theorem inf_qf {β : Type} [Finite β] {f : β → lang.Formula α}
    (h : ∀ i, (f i).IsQF) : (Formula.iInf f).IsQF := by
  let _ := Fintype.ofFinite β
  suffices aux : ∀ l : List β, ((l.map f).foldr (· ⊓ ·) ⊤).IsQF from aux _
  intro l
  induction l with
  | nil => exact BoundedFormula.IsQF.top
  | cons i l ih => exact (h i).inf ih

private theorem sup_qf {β : Type} [Finite β] {f : β → lang.Formula α}
    (h : ∀ i, (f i).IsQF) : (Formula.iSup f).IsQF := by
  let _ := Fintype.ofFinite β
  suffices aux : ∀ l : List β, ((l.map f).foldr (· ⊔ ·) ⊥).IsQF from aux _
  intro l
  induction l with
  | nil => exact BoundedFormula.isQF_bot
  | cons i l ih => exact (h i).sup ih

private theorem unary_qf (r : lang.Relations 1) (x : α) : (unary r x).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

private theorem same_qf {k : ℕ} (a b : Fin k → α) : (same a b).IsQF :=
  inf_qf fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF

theorem atom_qf (z : α) (a : Fin (width n) → α) (y : Fin (width (n+1)) → α) :
    (atom n z a y).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

theorem edge_qf (a : Fin (width n) → α) (t : α) : (edge n a t).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

theorem listed_qf (a : Fin (width n) → α) (t : α) : (listed n a t).IsQF :=
  (edge_qf ..).inf ((inf_qf fun _ => unary_qf ..).inf
    (inf_qf fun _ => inf_qf fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF.not))

theorem checkMatrix_qf (z : α) (a : Fin (width n) → α)
    (y y' : Fin (width (n+1)) → α) (t : α) : (checkMatrix n z a y y' t).IsQF :=
  (atom_qf ..).imp (((unary_qf ..).inf ((unary_qf ..).inf
    ((listed_qf ..).inf ((same_qf ..).sup (listed_qf ..))))).inf
      ((inf_qf fun _ => inf_qf fun _ => atom_qf ..).inf
        ((atom_qf ..).imp (sup_qf fun _ => same_qf ..))))

theorem supplyMatrix_qf (z : α) (a : Fin (width n) → α) (t : α)
    (y : Fin (width (n+1)) → α) : (supplyMatrix n z a t y).IsQF :=
  ((unary_qf ..).inf ((unary_qf ..).inf (edge_qf ..))).imp (atom_qf ..)

private theorem exs {k : ℕ} {φ : lang.BoundedFormula α k} (h : φ.IsExistential) :
    φ.exs.IsExistential := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.ex

private theorem relabel {k m : ℕ} {φ : lang.BoundedFormula α k} (h : φ.IsExistential)
    (f : α → Empty ⊕ Fin m) : (φ.relabel f).IsExistential :=
  BoundedFormula.IsExistential.recOn h (fun h => (h.relabel f).isExistential)
    (fun _ ih => by rw [BoundedFormula.relabel_ex]; exact ih.ex)

private theorem bind_qf {U W : Type} [Finite U] [Finite W]
    {φ : lang.Formula ((Empty ⊕ U) ⊕ W)} (h : φ.IsQF) :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧
      Formula.iAlls U (Formula.iExs W φ) = ψ.alls := by
  have h' : (Formula.iExs W φ).IsExistential := by
    unfold Formula.iExs
    exact exs (h.relabel _).isExistential
  unfold Formula.iAlls
  exact ⟨_, _, relabel h' _, rfl⟩

theorem forall_exists {σ : lang.Sentence} (h : σ ∈ theory n) :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls := by
  simp only [theory, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl
  · unfold check
    apply bind_qf
    exact checkMatrix_qf ..
  · unfold supply
    apply bind_qf
    exact supplyMatrix_qf ..

end MapClause

noncomputable def mapTheory : lang.Theory :=
  ⋃ (n : ℕ) (_ : NeZero n), MapClause.theory n

theorem mapTheory_forall_exists {σ : lang.Sentence} (h : σ ∈ mapTheory) :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls := by
  simp only [mapTheory, Set.mem_iUnion] at h
  obtain ⟨n, hn, hs⟩ := h
  exact MapClause.forall_exists n hs

theorem model_map_iff (M : Type) [lang.Structure M] :
    M ⊨ mapTheory ↔ ∀ (n : ℕ) [NeZero n], MapLaws n M := by
  simp only [mapTheory, ← MapClause.model_iff, Theory.model_iff, Set.forall_mem_iUnion]

end VCSimpler.FO.Auxiliary
