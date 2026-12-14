module

public import VCSimpler.FO.AuxiliaryTables
public import VCSimpler.FO.AuxiliaryWeights

/-! # The first-order checks on each light vertex set

A complete table is a conjunction of literals indexed by lists of vertices
and a pair of threshold indices. The only disjunction is over the finite
set of permitted tables. The disjunction may be empty.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure UnsignedCode

variable {M α ι : Type} [lang.Structure M] {n m : ℕ}

/-- Universal closure for a formula with an arbitrary finite set of parameters. -/
noncomputable def universal [Finite α] (φ : lang.Formula α) : lang.Sentence :=
  Formula.iAlls α (Formula.relabel Sum.inr φ)

theorem realize_universal [Finite α] (φ : lang.Formula α) :
    M ⊨ universal φ ↔ ∀ v : α → M, φ.Realize v := by
  rw [universal, Sentence.Realize, Formula.realize_iAlls]
  exact forall_congr' fun _ => Formula.realize_relabel

def formulaRel {k : ℕ} (R : lang.Relations k) (a : Fin k → α) :=
  R.formula (Term.var ∘ a)

theorem realize_formulaRel {k : ℕ} (R : lang.Relations k) (a : Fin k → α) (v : α → M) :
    (formulaRel R a).Realize v ↔ RelMap R (v ∘ a) := Formula.realize_rel

def MatchesRow (n : ℕ) [NeZero n] (a : Fin n → Fin (width n) → α) (i j : α) :=
  formulaRel (ForRule.tableSymbol .factorial n) (ForRule.pack .factorial a i j)

theorem realize_matchesRow [NeZero n] (a : Fin n → Fin (width n) → α) (i j : α) (v : α → M) :
    (MatchesRow n a i j).Realize v ↔ Row n (fun r => v ∘ a r) (v i) (v j) := by
  rw [MatchesRow,realize_formulaRel, Row, iff_eq_eq]
  apply congrArg (RelMap _)
  funext l
  cases l using Fin.addCases with
  | left l => simp [ForRule.pack,Function.uncurry]
  | right l =>
    simp only [Function.comp_apply,ForRule.pack,Fin.append_right]
    split <;> rfl

/-- All light sets are tested, including the empty set and those with unused vertices. -/
def Light (l : ℕ) (x : Fin m → M) (zero : M) : Prop :=
  (∀ i, Vertex l (x i)) ∧ ∀ i j, i ≠ j → Weight l (x i) (x j) zero

theorem Light.injective (h : WeightLaws M) {l} {x : Fin m → M} {z} (light : Light (m := m) l x z) :
    Function.Injective x :=
  fun i j e => Classical.byContradiction fun ne => (h.typed _ _ _ _ (light.2 i j ne)).2.2.1 e

namespace TableClause

noncomputable def light (l : ℕ) (x : Fin m → α) (z : α) : lang.Formula α :=
  (Formula.iInf fun i => (SortTag.vertices l).symbol.formula₁ (.var (x i))) ⊓
    Formula.iInf fun i => Formula.iInf fun j =>
      if i = j then ⊤ else formulaRel (weightSymbol l) ![x i,x j,z]

theorem realize_light (l : ℕ) (x : Fin m → α) (z : α) (v : α → M) :
    (light l x z).Realize v ↔ Light l (v ∘ x) (v z) := by
  simp only [light,Light, Formula.realize_inf, Formula.realize_iInf,Formula.realize_rel₁,
    Term.realize_var]
  refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j => ?_)
  by_cases e : i = j
  · simp [e]
  simp only [e, ↓reduceIte,realize_formulaRel]
  apply Iff.trans _ (show _ ↔ (i ≠ j → Weight l ((v ∘ x) i) ((v ∘ x) j) (v z)) from
    ⟨fun h _ => h,fun h => h e⟩)
  exact (Iff.of_eq (congrArg (RelMap (weightSymbol l)) (show
    v ∘ ![x i,x j,z] = ![v (x i),v (x j),v z] by funext r; fin_cases r <;> rfl)))

variable [NeZero n]

open scoped Classical in
noncomputable def diagram (q : Table n m) (x : Fin m → α) (t : Fin (n+1) → α) :
    lang.Formula α :=
  Formula.iInf fun a => Formula.iInf fun i => Formula.iInf fun j =>
    let φ := MatchesRow n (fun r => x ∘ a r) (t i) (t j)
    if q a i j then φ else φ.not

theorem realize_diagram (q : Table n m) (x : Fin m → α) (t : Fin (n+1) → α) (v : α → M) :
    (diagram q x t).Realize v ↔ q = readTable (v ∘ x) (v ∘ t) := by
  classical
  simp only [diagram, Formula.realize_iInf, funext_iff, eq_iff_iff]
  refine forall_congr' fun a => forall_congr' fun i => forall_congr' fun j => ?_
  by_cases h : q a i j
  · simp only [h, ↓reduceIte, true_iff, realize_matchesRow]
    rfl
  · simp only [h, ↓reduceIte, false_iff, Formula.realize_not, realize_matchesRow]
    rfl

noncomputable def check (menu : Menu) (x : Fin m → α) (t : Fin (n+1) → α) :
    lang.Formula α :=
  ((Formula.iInf fun i => (thresholdSymbol i.val).formula₁ (.var (t i))) ⊓
    light (n-1) x (t 0)).imp
    (Formula.iSup fun q : {q : Table n m // Permitted menu q} => diagram q.val x t)

theorem realize_check (menu : Menu) (x : Fin m → α) (t : Fin (n+1) → α) (v : α → M) :
    (check menu x t).Realize v ↔
      ((∀ i, Threshold i.val (v (t i))) ∧ Light (n-1) (v ∘ x) (v (t 0)) →
       Permitted menu (readTable (v ∘ x) (v ∘ t))) := by
  simp only [check,Formula.realize_imp,Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_rel₁, Term.realize_var, realize_light, Formula.realize_iSup, realize_diagram]
  refine imp_congr Iff.rfl ?_
  exact ⟨fun ⟨q,h⟩ => h ▸ q.property, fun h => ⟨⟨_,h⟩,rfl⟩⟩

noncomputable def sentence (menu : Menu) (n m : ℕ) [NeZero n] : lang.Sentence :=
  universal (check menu (Sum.inl : Fin m → Fin m ⊕ Fin (n+1)) Sum.inr)

theorem realize_sentence (menu : Menu) :
    M ⊨ sentence menu n m ↔ ∀ (x : Fin m → M) (t : Fin (n+1) → M),
      (∀ i, Threshold i.val (t i)) → Light (n-1) x (t 0) → Permitted menu (readTable x t) := by
  simp only [sentence, realize_universal, realize_check]
  exact ⟨fun h x t a b => h (Sum.elim x t) ⟨a,b⟩,fun h w ab => h _ _ ab.1 ab.2⟩

end TableClause

noncomputable def tableTheory (menu : Menu) : lang.Theory :=
  {σ | ∃ (n m : ℕ) (_ : NeZero n), m ≤ (n+1)*width n ∧ σ = TableClause.sentence menu n m}

def TableLaws (menu : Menu) (M : Type) [lang.Structure M] : Prop :=
  ∀ (n m : ℕ) [NeZero n], m ≤ (n+1)*width n → ∀ (x : Fin m → M) (t : Fin (n+1) → M),
    (∀ i, Threshold i.val (t i)) → Light (n-1) x (t 0) → Permitted menu (readTable x t)

theorem model_table_iff (menu : Menu) (M : Type) [lang.Structure M] :
    M ⊨ tableTheory menu ↔ TableLaws menu M := by
  rw [Theory.model_iff]
  constructor
  · exact fun h n m nz hm => (TableClause.realize_sentence menu).mp (h _ ⟨n,m,nz,hm,rfl⟩)
  · rintro h σ ⟨n,m,nz,hm,rfl⟩
    exact (TableClause.realize_sentence menu).mpr (h n m hm)

end VCSimpler.FO.Auxiliary
