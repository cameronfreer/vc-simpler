module

public import VCSimpler.FO.AuxiliaryOrder
import Mathlib.Data.Fintype.EquivFin

/-! # Exact finite diagrams and the one-element extension scheme S5

The caller chooses the unmarked symbols through a fixed height and supplies
the legal requests. All order values in the enlarged diagram are parameters.
Only one new node or vertex is quantified existentially.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

variable {α β : Type} {M : Type*} [lang.Structure M]

/-- Atomic data on a list of elements. Tuples may repeat entries. -/
structure Diagram (α : Type) where
  symbols : Finset (Σ n, lang.Relations n)
  truth : ∀ s : ↥symbols, (Fin s.val.1 → α) → Prop

private theorem inf_qf [Finite β] {f : β → lang.Formula α}
    (h : ∀ i, (f i).IsQF) : (Formula.iInf f).IsQF := by
  let _ := Fintype.ofFinite β
  suffices aux : ∀ l : List β, ((l.map f).foldr (· ⊓ ·) ⊤).IsQF from aux _
  intro l
  induction l with
  | nil => exact BoundedFormula.IsQF.top
  | cons i l ih => exact (h i).inf ih

namespace Diagram

open scoped Classical in
noncomputable def signed (p : Prop) (φ : lang.Formula α) : lang.Formula α :=
  if p then φ else φ.not

private theorem signed_qf (p : Prop) {φ : lang.Formula α} (h : φ.IsQF) :
    (signed p φ).IsQF := by
  unfold signed
  split
  · exact h
  · exact h.not

private theorem realize_signed (p : Prop) (φ : lang.Formula α) (v : α → M) :
    (signed p φ).Realize v ↔ (φ.Realize v ↔ p) := by
  by_cases h : p <;> simp [signed, h]

/-- Pull back the truth table, in particular along the inclusion of a root. -/
def restrict (D : Diagram α) (f : β → α) : Diagram β where
  symbols := D.symbols
  truth s t := D.truth s (f ∘ t)

/-- An induced copy for the selected symbols. -/
def Matches (D : Diagram α) (v : α → M) : Prop :=
  Function.Injective v ∧
    ∀ (s : ↥D.symbols) (t : Fin s.val.1 → α), RelMap s.val.2 (v ∘ t) ↔ D.truth s t

theorem Matches.restrict {D : Diagram α} {v : α → M} (h : D.Matches v) (e : β ↪ α) :
    (D.restrict e).Matches (v ∘ e) :=
  ⟨h.1.comp e.injective, fun s t => h.2 s (e ∘ t)⟩

variable [Finite α]

noncomputable def distinct (α : Type) [Finite α] : lang.Formula α :=
  Formula.iInf fun i => Formula.iInf fun j =>
    signed (i = j) (Term.equal (.var i) (.var j))

private theorem distinct_qf : (distinct α).IsQF :=
  inf_qf fun _ => inf_qf fun _ => signed_qf _ (BoundedFormula.IsAtomic.equal _ _).isQF

private theorem realize_distinct (v : α → M) :
    (distinct α).Realize v ↔ Function.Injective v := by
  simp only [distinct, Formula.realize_iInf, realize_signed, Formula.realize_equal, Term.realize_var]
  exact ⟨fun h _ _ => (h _ _).mp, fun h _ _ => h.eq_iff⟩

/-- Include all inequalities and both signs of atomic information, including
relations of arity zero and graph-of-function entries for undefined values. -/
noncomputable def formula (D : Diagram α) : lang.Formula α :=
  distinct α ⊓ Formula.iInf fun s : ↥D.symbols =>
    Formula.iInf fun t : Fin s.val.1 → α =>
      signed (D.truth s t) (s.val.2.formula fun i => .var (t i))

theorem formula_qf (D : Diagram α) : D.formula.IsQF := by
  unfold formula
  refine distinct_qf.inf (inf_qf fun s => inf_qf fun t => ?_)
  apply signed_qf
  exact (BoundedFormula.IsAtomic.rel _ _).isQF

theorem realize_iff (D : Diagram α) (v : α → M) :
    D.formula.Realize v ↔ D.Matches v := by
  simp only [formula, Formula.realize_inf, realize_distinct, Formula.realize_iInf,
    realize_signed, Formula.realize_rel, Term.realize_var, Matches, Function.comp_def]

end Diagram

/-- I indexes the old order values, U all prescribed order values, and X
the old nodes and vertices. The last Unit position is the new node or vertex.
The threshold positions already belong to the root. -/
structure ExtensionRequest (I U X : Type) where
  old : I ↪ U
  height : ℕ
  named : Fin (height + 1) → I
  lt : U → U → Prop
  sort : X ⊕ Unit → SortTag
  nonorder : ∀ i, sort i ≠ .order
  full : Diagram ((U ⊕ X) ⊕ Unit)

namespace ExtensionRequest

open Diagram

variable {I U X : Type} (q : ExtensionRequest I U X)

/-- The root omits the new element and every newly specified order value. -/
def root : Diagram (I ⊕ X) :=
  q.full.restrict (fun z => .inl (Sum.map q.old id z))

/-- The order list includes the named thresholds, so comparisons with
these positions also specify the cuts of the new order parameters. -/
def Ordered (u : U → M) : Prop :=
  Function.Injective u ∧ (∀ i, InOrder (u i)) ∧
    (∀ i j, Below (u i) (u j) ↔ q.lt i j) ∧
    ∀ (k : Fin (q.height + 1)) i, Threshold k.val (u i) ↔ i = q.old (q.named k)

/-- The semantic S5 request. The order condition sees every prescribed value.
The root sees just the restriction of u to the old order indices. -/
def Holds (M : Type*) [lang.Structure M] : Prop :=
  ∀ (u : U → M) (x : X → M), q.Ordered u → (∀ i, InSort (q.sort (.inl i)) (x i)) →
    q.root.Matches (Sum.elim (u ∘ q.old) x) →
    ∃ y : M, InSort (q.sort (.inr ())) y ∧
      q.full.Matches (Sum.elim (Sum.elim u x) (fun _ => y))

variable [Finite U]

noncomputable def theta : lang.Formula U :=
  distinct U ⊓ ((Formula.iInf fun i => SortTag.order.symbol.formula₁ (.var i)) ⊓
    ((Formula.iInf fun i => Formula.iInf fun j =>
        signed (q.lt i j) (ltSymbol.formula₂ (.var i) (.var j))) ⊓
      Formula.iInf fun k : Fin (q.height + 1) => Formula.iInf fun i =>
        signed (i = q.old (q.named k)) ((thresholdSymbol k.val).formula₁ (.var i))))

theorem theta_qf : q.theta.IsQF := by
  unfold theta
  refine distinct_qf.inf (BoundedFormula.IsQF.inf ?_ (BoundedFormula.IsQF.inf ?_ ?_))
  · exact inf_qf fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF
  all_goals
    refine inf_qf fun _ => inf_qf fun _ => ?_
    apply signed_qf
    exact (BoundedFormula.IsAtomic.rel _ _).isQF

theorem realize_theta (u : U → M) : q.theta.Realize u ↔ q.Ordered u := by
  simp only [theta, Formula.realize_inf, realize_distinct, Formula.realize_iInf, realize_signed,
    Formula.realize_rel₁, Formula.realize_rel₂, Term.realize_var, Ordered, InOrder, InSort,
    Below, Threshold]

variable [Finite I] [Finite X]

/-- The order condition uses all U variables. The root diagram has no
occurrences of the last variable or of order variables outside the root. -/
noncomputable def matrix : lang.Formula ((U ⊕ X) ⊕ Unit) :=
  ((Formula.relabel (fun i => .inl (.inl i)) q.theta ⊓
    ((Formula.iInf fun i => (q.sort (.inl i)).symbol.formula₁ (.var (.inl (.inr i)))) ⊓
      Formula.relabel (fun z => .inl (Sum.map q.old id z)) q.root.formula)).imp
    ((q.sort (.inr ())).symbol.formula₁ (.var (.inr ())) ⊓ q.full.formula))

private theorem relabel_qf (f : α → β) {φ : lang.Formula α} (h : φ.IsQF) :
    (Formula.relabel f φ).IsQF :=
  h.relabel (Sum.inl ∘ f)

theorem matrix_qf : q.matrix.IsQF := by
  unfold matrix
  refine BoundedFormula.IsQF.imp
    ((relabel_qf _ q.theta_qf).inf (BoundedFormula.IsQF.inf ?_ (relabel_qf _ q.root.formula_qf)))
    (BoundedFormula.IsQF.inf ?_ q.full.formula_qf)
  · exact inf_qf fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF
  · exact (BoundedFormula.IsAtomic.rel _ _).isQF

theorem realize_matrix (u : U → M) (x : X → M) (y : M) :
    q.matrix.Realize (Sum.elim (Sum.elim u x) (fun _ => y)) ↔
      (q.Ordered u ∧ (∀ i, InSort (q.sort (.inl i)) (x i)) ∧
        q.root.Matches (Sum.elim (u ∘ q.old) x) →
        InSort (q.sort (.inr ())) y ∧ q.full.Matches (Sum.elim (Sum.elim u x) (fun _ => y))) := by
  have restrict : (fun z => Sum.elim u x (Sum.map q.old (id : X → X) z)) =
      Sum.elim (fun i => u (q.old i)) x := by
    funext z
    cases z <;> rfl
  simp only [matrix, Formula.realize_imp, Formula.realize_inf, Formula.realize_relabel,
    Formula.realize_iInf, Formula.realize_rel₁, Term.realize_var,
    realize_theta, Diagram.realize_iff, Function.comp_def, Sum.elim_inl, Sum.elim_inr, InSort]
  rw [restrict]

/-- Bind the entire parameter list universally, then exactly one witness. -/
def bindOne {n : ℕ} (e : α ≃ Fin n) (φ : lang.Formula (α ⊕ Unit)) : lang.Sentence :=
  (BoundedFormula.relabel (Sum.inr : Fin (n+1) → Empty ⊕ Fin (n+1))
    (Formula.relabel (Sum.elim (fun i => (e i).castSucc) (fun _ => Fin.last n)) φ)).ex.alls

theorem realize_bindOne {n : ℕ} (e : α ≃ Fin n) (φ : lang.Formula (α ⊕ Unit)) :
    M ⊨ bindOne e φ ↔ ∀ v : α → M, ∃ y : M, φ.Realize (Sum.elim v (fun _ => y)) := by
  have subst (v : Fin n → M) (y : M) :
      (Fin.snoc v y : Fin (n+1) → M) ∘
        Sum.elim (fun i => (e i).castSucc) (fun _ : Unit => Fin.last n) =
      Sum.elim (v ∘ e) (fun _ => y) := by
    funext z
    cases z <;> simp
  simp only [bindOne, Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_ex,
    Formula.realize_relabel_sumInr, Formula.realize_relabel, subst]
  refine ⟨fun h v => ?_, fun h v => h (v ∘ e)⟩
  simpa [Function.comp_def] using h (v ∘ e.symm)

noncomputable def sentence : lang.Sentence :=
  let _ := Fintype.ofFinite (U ⊕ X)
  bindOne (Fintype.equivFin _) q.matrix

/-- The existential block has length one, even if many order values are new. -/
theorem single_witness :
    ∃ n, ∃ ψ : lang.BoundedFormula Empty (n+1), ψ.IsQF ∧ q.sentence = ψ.ex.alls := by
  unfold sentence bindOne
  refine ⟨_, _, ?_, rfl⟩
  exact (relabel_qf _ q.matrix_qf).relabel _

theorem forall_exists :
    ∃ n, ∃ ψ : lang.BoundedFormula Empty n, ψ.IsExistential ∧ q.sentence = ψ.alls := by
  obtain ⟨n, ψ, h, eq⟩ := q.single_witness
  exact ⟨n, ψ.ex, h.isExistential.ex, eq⟩

/-- S5 quantifies the order values of the entire extension before the
witness. If the antecedent fails, the position of t₀ gives a dummy witness
even without a nonemptiness hypothesis on the ambient structure. -/
theorem realize_iff (M : Type*) [lang.Structure M] : M ⊨ q.sentence ↔ q.Holds M := by
  unfold sentence
  rw [realize_bindOne]
  constructor
  · intro h u x ord sorts root
    obtain ⟨y, hy⟩ := h (Sum.elim u x)
    exact ⟨y, (q.realize_matrix u x y).mp hy ⟨ord, sorts, root⟩⟩
  · intro h v
    let u (i) := v (.inl i)
    let x (i) := v (.inr i)
    have eq : v = Sum.elim u x := by funext z; cases z <;> rfl
    rw [eq]
    by_cases ready : q.Ordered u ∧ (∀ i, InSort (q.sort (.inl i)) (x i)) ∧
        q.root.Matches (Sum.elim (u ∘ q.old) x)
    · obtain ⟨y, hy⟩ := h u x ready.1 ready.2.1 ready.2.2
      exact ⟨y, (q.realize_matrix u x y).mpr fun _ => hy⟩
    · exact ⟨u (q.old (q.named 0)), (q.realize_matrix ..).mpr fun p => (ready p).elim⟩

end ExtensionRequest

variable {ι : Type*} {I U X : ι → Type}
  [∀ i, Finite (I i)] [∀ i, Finite (U i)] [∀ i, Finite (X i)]

/-- The index type can range over legal requests of different finite sizes. -/
noncomputable def extensionTheory (requests : ∀ i, ExtensionRequest (I i) (U i) (X i)) :
    lang.Theory :=
  Set.range fun i => (requests i).sentence

theorem extensionTheory_forall_exists {requests : ∀ i, ExtensionRequest (I i) (U i) (X i)}
    {σ : lang.Sentence} (h : σ ∈ extensionTheory requests) :
    ∃ n, ∃ ψ : lang.BoundedFormula Empty n, ψ.IsExistential ∧ σ = ψ.alls := by
  obtain ⟨i, rfl⟩ := h
  exact (requests i).forall_exists

theorem model_extension_iff (requests : ∀ i, ExtensionRequest (I i) (U i) (X i))
    (M : Type*) [lang.Structure M] :
    M ⊨ extensionTheory requests ↔ ∀ i, (requests i).Holds M := by
  simp only [Theory.model_iff, extensionTheory, Set.forall_mem_range, ExtensionRequest.realize_iff]

end VCSimpler.FO.Auxiliary
