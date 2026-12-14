module

public import VCSimpler.FO.TriangleInterpretation
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Sigma

/-! # Universal-existential axioms for the triangle interpretation

Use separate witnesses for the two signs of each atom. Premise witnesses
become universal variables, while conclusion witnesses remain existential.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.T2

open FirstOrder FirstOrder.Language HubFormulas

variable {α β V : Type} {n : ℕ}

/-- An existential block with a quantifier-free adjacency matrix. -/
structure Matrix (α : Type) where
  Vars : Type
  [finite : Finite Vars]
  body : lang.Formula (α ⊕ Vars)
  qf : body.IsQF

attribute [instance] Matrix.finite

namespace Matrix

def Holds (p : Matrix α) (G : SimpleGraph V) (v : α → V) : Prop :=
  letI := model G
  ∃ w, p.body.Realize (Sum.elim v w)

/-- Close just the witness variables, leaving all parameters free. -/
noncomputable def formula (p : Matrix α) : lang.Formula α :=
  Formula.iExs p.Vars p.body

theorem formula_existential (p : Matrix α) : p.formula.IsExistential :=
  close p.qf

theorem realize_formula (p : Matrix α) (G : SimpleGraph V) (v : α → V) :
    letI := model G
    p.formula.Realize v ↔ p.Holds G v := by
  let := model G
  exact Formula.realize_iExs

theorem rename_qf {φ : lang.Formula α} (h : φ.IsQF) (f : α → β) :
    (Formula.relabel f φ).IsQF :=
  h.relabel (Sum.inl ∘ f)

def pure (φ : lang.Formula α) (h : φ.IsQF) : Matrix α where
  Vars := Empty
  body := Formula.relabel Sum.inl φ
  qf := rename_qf h _

theorem holds_pure (G : SimpleGraph V) (v : α → V) (φ : lang.Formula α) (h : φ.IsQF) :
    letI := model G
    (pure φ h).Holds G v ↔ φ.Realize v := by
  let := model G
  simp only [Holds, pure, Formula.realize_relabel, Sum.elim_comp_inl]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Empty.elim, h⟩⟩

def rename (p : Matrix α) (f : α → β) : Matrix β where
  Vars := p.Vars
  body := Formula.relabel (Sum.map f id) p.body
  qf := rename_qf p.qf _

theorem holds_rename (p : Matrix α) (f : α → β) (G : SimpleGraph V) (v : β → V) :
    (p.rename f).Holds G v ↔ p.Holds G (v ∘ f) := by
  let := model G
  simp only [Holds, rename, Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]

/-- Allocate disjoint witnesses for two Boolean operands. -/
def combine (p q : Matrix α) (b : Bool) : Matrix α where
  Vars := p.Vars ⊕ q.Vars
  body :=
    let a := Formula.relabel (Sum.map id Sum.inl) p.body
    let c := Formula.relabel (Sum.map id Sum.inr) q.body
    if b then a ⊓ c else a ⊔ c
  qf := by
    dsimp only
    split
    · exact (rename_qf p.qf _).inf (rename_qf q.qf _)
    · exact (rename_qf p.qf _).sup (rename_qf q.qf _)

theorem holds_and (p q : Matrix α) (G : SimpleGraph V) (v : α → V) :
    (p.combine q true).Holds G v ↔ p.Holds G v ∧ q.Holds G v := by
  let := model G
  simp only [Holds, combine, ite_true, Formula.realize_inf, Formula.realize_relabel,
    Sum.elim_comp_map, Function.comp_id]
  exact ⟨fun ⟨_, a, b⟩ => ⟨⟨_, a⟩, ⟨_, b⟩⟩, fun ⟨⟨w, a⟩, ⟨z, b⟩⟩ => ⟨Sum.elim w z, a, b⟩⟩

theorem holds_or_of (p q : Matrix α) (G : SimpleGraph V) (v : α → V)
    (pad : p.Vars ⊕ q.Vars → V) :
    (p.combine q false).Holds G v ↔ p.Holds G v ∨ q.Holds G v := by
  let := model G
  simp only [Holds, combine, Bool.false_eq_true, ite_false, Formula.realize_sup,
    Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
  constructor
  · rintro ⟨_, h | h⟩
    · exact .inl ⟨_, h⟩
    · exact .inr ⟨_, h⟩
  · rintro (⟨w, h⟩ | ⟨w, h⟩)
    · exact ⟨Sum.elim w (pad ∘ Sum.inr), .inl h⟩
    · exact ⟨Sum.elim (pad ∘ Sum.inl) w, .inr h⟩

theorem holds_or [Nonempty V] (p q : Matrix α) (G : SimpleGraph V) (v : α → V) :
    (p.combine q false).Holds G v ↔ p.Holds G v ∨ q.Holds G v :=
  holds_or_of p q G v (fun _ => Classical.arbitrary V)

theorem of_or (p q : Matrix α) (G : SimpleGraph V) (v : α → V)
    (h : (p.combine q false).Holds G v) : p.Holds G v ∨ q.Holds G v :=
  (holds_or_of p q G v h.choose).mp h

def bind (p : Matrix (α ⊕ β)) [Finite β] : Matrix α where
  Vars := β ⊕ p.Vars
  body := Formula.relabel (Equiv.sumAssoc α β p.Vars) p.body
  qf := rename_qf p.qf _

theorem holds_bind [Finite β] (p : Matrix (α ⊕ β)) (G : SimpleGraph V) (v : α → V) :
    p.bind.Holds G v ↔ ∃ w, p.Holds G (Sum.elim v w) := by
  let := model G
  have eq (f : β ⊕ p.Vars → V) :
      Sum.elim v f ∘ Equiv.sumAssoc α β p.Vars =
        Sum.elim (Sum.elim v (f ∘ Sum.inl)) (f ∘ Sum.inr) := by
    funext i
    rcases i with (i | i) | i <;> rfl
  simp only [Holds, bind, Formula.realize_relabel, eq]
  exact ⟨fun ⟨_, h⟩ => ⟨_, _, h⟩, fun ⟨w, z, h⟩ => ⟨Sum.elim w z, h⟩⟩

private theorem ex_relabel {k m : ℕ} {φ : lang.BoundedFormula α k}
    (h : φ.IsExistential) (f : α → Empty ⊕ Fin m) : (φ.relabel f).IsExistential :=
  BoundedFormula.IsExistential.recOn h (fun h => (h.relabel f).isExistential)
    (fun _ ih => by rw [BoundedFormula.relabel_ex]; exact ih.ex)

/-- Quantify the premise witnesses with the parameters of the rule. -/
noncomputable def rule [Finite α] (p q : Matrix α) : lang.Sentence :=
  Formula.iAlls (α ⊕ p.Vars) (Formula.iExs q.Vars
    ((Formula.relabel (Sum.inl ∘ Sum.inr) p.body).imp
      (Formula.relabel (Sum.map (Sum.inr ∘ Sum.inl) id) q.body)))

theorem rule_forall_exists [Finite α] (p q : Matrix α) :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ p.rule q = ψ.alls := by
  unfold rule Formula.iAlls
  exact ⟨_, _, ex_relabel (close ((rename_qf p.qf _).imp (rename_qf q.qf _))) _, rfl⟩

theorem realize_rule_of [Finite α] (p q : Matrix α) (G : SimpleGraph V)
    (fill : letI := model G
            ∀ f : α ⊕ p.Vars → V, ¬ p.body.Realize f → Nonempty (q.Vars → V)) :
    letI := model G
    V ⊨ p.rule q ↔ ∀ v, p.Holds G v → q.Holds G v := by
  let := model G
  simp only [rule, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id,
    ← Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inr]
  constructor
  · rintro h v ⟨w, hw⟩
    obtain ⟨z, hz⟩ := h (Sum.elim v w)
    exact ⟨z, hz hw⟩
  · intro h f
    by_cases a : p.body.Realize f
    · obtain ⟨z, hz⟩ := h (f ∘ Sum.inl) ⟨f ∘ Sum.inr, by simpa using a⟩
      exact ⟨z, fun _ => hz⟩
    · exact ⟨(fill f a).some, fun j => (a j).elim⟩

theorem realize_rule [Finite α] [Nonempty V] (p q : Matrix α) (G : SimpleGraph V) :
    letI := model G
    V ⊨ p.rule q ↔ ∀ v, p.Holds G v → q.Holds G v :=
  realize_rule_of p q G fun _ _ => ⟨fun _ => Classical.arbitrary V⟩

theorem sup_qf [Finite β] {f : β → lang.Formula α} (h : ∀ i, (f i).IsQF) :
    (Formula.iSup f).IsQF := by
  let _ := Fintype.ofFinite β
  suffices aux : ∀ l : List β, ((l.map f).foldr (· ⊔ ·) ⊥).IsQF from aux _
  intro l
  induction l with
  | nil => exact BoundedFormula.isQF_bot
  | cons i l ih => exact (h i).sup ih

noncomputable def any [Finite β] (p : β → Matrix α) : Matrix α where
  Vars := Σ i, (p i).Vars
  body := Formula.iSup fun i => Formula.relabel (Sum.map id (Sigma.mk i)) (p i).body
  qf := sup_qf fun i => rename_qf (p i).qf _

theorem holds_any_of [Finite β] (p : β → Matrix α) (G : SimpleGraph V) (v : α → V)
    (fill : (∃ i, (p i).Holds G v) → Nonempty V) :
    (any p).Holds G v ↔ ∃ i, (p i).Holds G v := by
  classical
  let := model G
  simp only [Holds, any, Formula.realize_iSup, Formula.realize_relabel,
    Sum.elim_comp_map, Function.comp_id]
  constructor
  · exact fun ⟨w, i, h⟩ => ⟨i, _, h⟩
  · rintro ⟨i, w, h⟩
    have := fill ⟨i, w, h⟩
    let f : (Σ i, (p i).Vars) → V := fun ⟨j, x⟩ =>
      if e : j = i then w (e ▸ x) else Classical.arbitrary V
    refine ⟨f, i, ?_⟩
    have eq : f ∘ Sigma.mk (β := fun j => (p j).Vars) i = w := by
      funext x
      simp [f]
    rwa [eq]

theorem holds_any [Finite β] [Nonempty V] (p : β → Matrix α) (G : SimpleGraph V) (v : α → V) :
    (any p).Holds G v ↔ ∃ i, (p i).Holds G v :=
  holds_any_of p G v fun _ => inferInstance

theorem toFormula_qf {φ : lang.BoundedFormula α n} (h : φ.IsQF) :
    φ.toFormula.IsQF := by
  induction h with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h =>
    cases h with
    | equal => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ i j => exact i.imp j

theorem next_snoc (v : α → V) (x : Fin n → V) (z : Unit → V) :
    Sum.elim (Sum.elim v x) z ∘ next = Sum.elim v (Fin.snoc x (z ())) := by
  funext i
  rcases i with i | i
  · rfl
  · cases i using Fin.lastCases with
    | last => simp [next]
    | cast j => simp [next]

/-- Syntactic decomposition of a prenex existential formula. Each step
moves one bound variable to the witness list. -/
inductive Opens : {n : ℕ} → lang.BoundedFormula α n → Matrix (α ⊕ Fin n) → Prop
  | qf {n : ℕ} {φ : lang.BoundedFormula α n} (h : φ.IsQF) :
      Opens φ (pure _ (toFormula_qf h))
  | ex {n : ℕ} {φ : lang.BoundedFormula α (n+1)} {p} (h : Opens φ p) :
      Opens φ.ex (p.rename next).bind

theorem of_existential {φ : lang.BoundedFormula α n} (h : φ.IsExistential) :
    ∃ p, Opens φ p := by
  induction h with
  | of_isQF h => exact ⟨_, .qf h⟩
  | ex _ ih => exact ⟨_, .ex ih.choose_spec⟩

theorem Opens.holds {φ : lang.BoundedFormula α n} {p} (h : Opens φ p)
    (G : SimpleGraph V) (v : α → V) (x : Fin n → V) :
    letI := model G
    p.Holds G (Sum.elim v x) ↔ φ.Realize v x := by
  let := model G
  induction h with
  | qf h =>
    rw [holds_pure, BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]
  | ex _ ih =>
    simp only [holds_bind, holds_rename, next_snoc, ih, BoundedFormula.realize_ex]
    exact ⟨fun ⟨z, hz⟩ => ⟨z (), hz⟩, fun ⟨y, hy⟩ => ⟨fun _ => y, hy⟩⟩

noncomputable def ofFormula (φ : lang.Formula α) (h : φ.IsExistential) : Matrix α :=
  (of_existential h).choose.rename (Sum.elim id Fin.elim0)

theorem holds_ofFormula (G : SimpleGraph V) (v : α → V) (φ : lang.Formula α) (h : φ.IsExistential) :
    letI := model G
    (ofFormula φ h).Holds G v ↔ φ.Realize v := by
  let := model G
  rw [ofFormula, holds_rename, show v ∘ Sum.elim id Fin.elim0 = Sum.elim v default by
    funext i; rcases i with i | i; rfl; exact Fin.elim0 i]
  exact (of_existential h).choose_spec.holds G v default

end Matrix

/-- All parameters are centers, with four witnesses for each. -/
noncomputable def centers (n : ℕ) : Matrix (Fin n) where
  Vars := Fin n × Fin 4
  body := Formula.iInf fun i => T1.ownerMatrix (.inl i) (.inr (i, 0)) (.inr (i, 1))
    (.inr (i, 2)) (.inr (i, 3))
  qf := all_qf fun _ => T1.ownerMatrix_qf ..

theorem holds_centers (G : SimpleGraph V) (v : Fin n → V) :
    (centers n).Holds G v ↔ ∀ i, Owner G (v i) := by
  let := model G
  simp only [Matrix.Holds, centers, Formula.realize_iInf, T1.realize_ownerMatrix,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · exact fun ⟨w, h⟩ i => ⟨_, _, _, _, h i⟩
  · intro h
    choose a b c d hw using h
    exact ⟨Function.uncurry fun i => ![a i, b i, c i, d i], hw⟩

theorem realize_center_rule (p : Matrix (Fin n)) (G : SimpleGraph V) :
    letI := model G
    V ⊨ (centers n).rule p ↔ ∀ v, (∀ i, Owner G (v i)) → p.Holds G v := by
  let := model G
  rw [Matrix.realize_rule_of]
  · simp only [holds_centers]
  · intro f hf
    cases n with
    | zero =>
      obtain ⟨w, hw⟩ := (holds_centers G (f ∘ Sum.inl)).mpr fun i => Fin.elim0 i
      have he : Sum.elim (f ∘ Sum.inl) w = f := by
        funext i
        rcases i with i | i
        · rfl
        · exact Fin.elim0 i.1
      exact (hf (he ▸ hw)).elim
    | succ n => exact ⟨fun _ => f (.inl 0)⟩

theorem guard_qf (p : TestIndices.Pattern n) : (guard p).IsQF := by
  unfold guard
  refine all_qf fun i => all_qf fun j => ?_
  split
  · exact eq_qf ..
  · exact (eq_qf ..).not

local instance : Finite (TestIndices.Pattern n) := by
  unfold TestIndices.Pattern
  infer_instance

variable {L : Language.{0,0}} [∀ n, Countable (L.Relations n)]

/-- The guarded disjunction over equality patterns uses a single witness block. -/
noncomputable def literalMatrix (R : L.Relations n) (s : Bool) : Matrix (Fin n) :=
  Matrix.any fun p : TestIndices.Pattern n =>
    (Matrix.pure _ (guard_qf p)).combine
      ((Matrix.ofFormula _ (test_existential
        (TestIndices.Atom.mk n R s p).arity_le_size)).rename p.position) true

theorem nonempty_of_literal (G : SimpleGraph V) (R : L.Relations n) (s : Bool)
    (v : Fin n → V) :
    letI := model G
    (literal R s).Realize v → Nonempty V := by
  let := model G
  intro h
  obtain ⟨c, _⟩ := (realize_test G (TestIndices.arguments v)
    (TestIndices.Atom.ofTuple R s v).arity_le_size).mp ((realize_literal G R s v).mp h)
  exact ⟨c ⟨0, lt_of_lt_of_le (by decide : 0 < 6) (TestIndices.Atom.ofTuple R s v).six_le_size⟩⟩

theorem holds_literal (G : SimpleGraph V) (R : L.Relations n) (s : Bool) (v : Fin n → V) :
    letI := model G
    (literalMatrix R s).Holds G v ↔ (literal R s).Realize v := by
  let := model G
  unfold literalMatrix
  refine (Matrix.holds_any_of _ G v ?_).trans ?_
  · intro a
    obtain ⟨p, hp⟩ := a
    have h := test_existential (TestIndices.Atom.mk n R s p).arity_le_size
    have ht := (Matrix.holds_rename (Matrix.ofFormula _ h) p.position G v).mp
      ((Matrix.holds_and _ _ G v).mp hp).2
    obtain ⟨c, _⟩ := (realize_test G _ _).mp
      ((Matrix.holds_ofFormula G _ _ h).mp ht)
    exact ⟨c ⟨0, lt_of_lt_of_le (by decide : 0 < 6)
      (TestIndices.Atom.mk n R s p).six_le_size⟩⟩
  · simp only [Matrix.holds_and, Matrix.holds_pure, literal, Formula.realize_iSup,
      Formula.realize_inf, Formula.realize_relabel]
    refine exists_congr fun p => and_congr_right fun _ => ?_
    have h := test_existential (TestIndices.Atom.mk n R s p).arity_le_size
    exact (Matrix.holds_rename (Matrix.ofFormula _ h) p.position G v).trans
      (Matrix.holds_ofFormula G (v ∘ p.position) _ h)

/-- Each sign of the guarded literal admits a single existential formula. -/
theorem literal_existential (R : L.Relations n) (s : Bool) :
    ∃ ψ : lang.Formula (Fin n), ψ.IsExistential ∧
      ∀ {V : Type} (G : SimpleGraph V) (v : Fin n → V),
        letI := model G
        ψ.Realize v ↔ (literal R s).Realize v :=
  ⟨_, (literalMatrix R s).formula_existential, fun G v =>
    ((literalMatrix R s).realize_formula G v).trans (holds_literal G R s v)⟩

noncomputable def total (R : L.Relations n) : lang.Sentence :=
  (centers n).rule ((literalMatrix R true).combine (literalMatrix R false) false)

noncomputable def noConflict (R : L.Relations n) : lang.Sentence :=
  ((centers n).combine ((literalMatrix R true).combine (literalMatrix R false) true) true).rule
    (Matrix.pure ⊥ BoundedFormula.isQF_bot)

theorem realize_exclusive_rules (G : SimpleGraph V) (R : L.Relations n) :
    letI := model G
    (V ⊨ total R ∧ V ⊨ noConflict R) ↔ V ⊨ exclusive R := by
  let := model G
  rw [total, realize_center_rule, noConflict, Matrix.realize_rule_of _ _ G
    (fun _ _ => ⟨Empty.elim⟩), realize_exclusive]
  simp only [holds_centers, Matrix.holds_and, Matrix.holds_pure, Formula.realize_bot, holds_literal]
  constructor
  · rintro ⟨a, b⟩ w hw
    have hor := Matrix.of_or _ _ G w (a w hw)
    rw [holds_literal, holds_literal] at hor
    exact ⟨fun hp hn => b w ⟨hw, hp, hn⟩, fun hn => hor.resolve_right hn⟩
  · intro h
    refine ⟨?_, fun w ⟨hw, hp, hn⟩ => (h w hw).mp hp hn⟩
    intro w hw
    by_cases hn : (literal R false).Realize w
    · have := nonempty_of_literal G R false w hn
      exact (Matrix.holds_or _ _ G w).mpr (.inr ((holds_literal G _ _ w).mpr hn))
    · have hp := (h w hw).mpr hn
      have := nonempty_of_literal G R true w hp
      exact (Matrix.holds_or _ _ G w).mpr (.inl ((holds_literal G _ _ w).mpr hp))

/-- The test signs are complementary on every tuple of centers. -/
def Signs (L : Language.{0,0}) [∀ n, Countable (L.Relations n)] (G : SimpleGraph V) : Prop :=
  letI := model G
  ∀ {n}, ∀ R : L.Relations n, V ⊨ exclusive R

variable [L.IsRelational]

def slot (t : L.Term (Empty ⊕ Fin n)) : Fin n :=
  Sum.elim Empty.elim id (index t)

omit [∀ n, Countable (L.Relations n)] in
private theorem slot_realize {X : Type} [L.Structure X] (x : Fin n → X)
    (t : L.Term (Empty ⊕ Fin n)) :
    t.realize (Sum.elim default x) = x (slot t) := by
  cases t with
  | var a => rcases a with a | i
             · exact Empty.elim a
             · rfl
  | func f _ => exact isEmptyElim f

/-- Syntactic translation of the two signs of a quantifier-free formula.
For implication, the positive matrix witnesses a false antecedent or a
true consequent. The negative matrix witnesses the opposite pair. -/
inductive Signed : L.BoundedFormula Empty n → Matrix (Fin n) → Matrix (Fin n) → Prop
  | falsum : Signed .falsum (Matrix.pure ⊥ BoundedFormula.isQF_bot)
      (Matrix.pure ⊤ BoundedFormula.IsQF.top)
  | equal (t u : L.Term (Empty ⊕ Fin n)) :
      Signed (.equal t u) (Matrix.pure _ (eq_qf (slot t) (slot u)))
        (Matrix.pure _ (eq_qf (slot t) (slot u)).not)
  | rel {k} (R : L.Relations k) (ts : Fin k → L.Term (Empty ⊕ Fin n)) :
      Signed (.rel R ts) ((literalMatrix R true).rename (slot ∘ ts))
        ((literalMatrix R false).rename (slot ∘ ts))
  | imp {φ ψ : L.BoundedFormula Empty n} {p q r s}
      (a : Signed φ p q) (b : Signed ψ r s) :
      Signed (φ.imp ψ) (q.combine r false) (p.combine s true)

theorem qf_matrices {φ : L.BoundedFormula Empty n} (h : φ.IsQF) :
    ∃ p q, Signed φ p q := by
  induction h with
  | falsum => exact ⟨_, _, .falsum⟩
  | of_isAtomic a =>
    cases a with
    | equal t u => exact ⟨_, _, .equal t u⟩
    | rel R ts => exact ⟨_, _, .rel R ts⟩
  | imp _ _ i j =>
    obtain ⟨_, _, a⟩ := i
    obtain ⟨_, _, b⟩ := j
    exact ⟨_, _, .imp a b⟩

/-- A signed atom on a tuple always supplies a vertex for unused witnesses,
including when its arity is zero. Pure equality needs no witnesses. -/
theorem Signed.padding {φ : L.BoundedFormula Empty n} {p q} (h : Signed φ p q)
    (G : SimpleGraph V) (signs : Signs L G) (x : Fin n → {a // Owner G a}) :
    Nonempty (p.Vars → V) ∧ Nonempty (q.Vars → V) := by
  let := model G
  induction h with
  | falsum | equal => exact ⟨⟨Empty.elim⟩, ⟨Empty.elim⟩⟩
  | rel R ts =>
    let v := Subtype.val ∘ x ∘ (slot ∘ ts)
    have hs := (realize_exclusive G R).mp (signs R) v (fun i => (x (slot (ts i))).property)
    have a : Nonempty V := by
      by_cases hn : (literal R false).Realize v
      · exact nonempty_of_literal G R false v hn
      · exact nonempty_of_literal G R true v (hs.mpr hn)
    exact ⟨⟨fun _ => a.some⟩, ⟨fun _ => a.some⟩⟩
  | imp _ _ i j =>
    exact ⟨⟨Sum.elim i.2.some j.1.some⟩, ⟨Sum.elim i.1.some j.2.some⟩⟩

theorem Signed.holds {φ : L.BoundedFormula Empty n} {p q} (h : Signed φ p q)
    (G : SimpleGraph V) (signs : Signs L G) (x : Fin n → {a // Owner G a}) :
    letI := decode L G
    (p.Holds G (Subtype.val ∘ x) ↔ φ.Realize default x) ∧
    (q.Holds G (Subtype.val ∘ x) ↔ ¬ φ.Realize default x) := by
  let := model G
  let := decode L G
  induction h with
  | falsum => simp [Matrix.holds_pure, BoundedFormula.Realize]
  | equal t u =>
    simp only [Matrix.holds_pure, Formula.realize_not, realize_eq, Function.comp_apply,
      Subtype.val_inj, BoundedFormula.Realize, slot_realize, iff_self, and_self]
  | rel R ts =>
    let y := x ∘ (slot ∘ ts)
    have hs := (realize_exclusive G R).mp (signs R) (Subtype.val ∘ y) (fun i => (y i).property)
    simp only [Matrix.holds_rename, holds_literal, BoundedFormula.Realize, slot_realize]
    change (_ ↔ (literal R true).Realize (Subtype.val ∘ y)) ∧
      (_ ↔ ¬ (literal R true).Realize (Subtype.val ∘ y))
    exact ⟨Iff.rfl, by rw [hs, not_not]; rfl⟩
  | imp a b i j =>
    let pad := Sum.elim (a.padding G signs x).2.some (b.padding G signs x).1.some
    rw [Matrix.holds_or_of _ _ _ _ pad, Matrix.holds_and, i.1, i.2, j.1, j.2,
      BoundedFormula.realize_imp]
    exact ⟨imp_iff_not_or.symm, not_imp.symm⟩

omit [∀ n, Countable (L.Relations n)] [L.IsRelational] in
theorem center_existential (x : α) : (center x).IsExistential :=
  close (T1.ownerMatrix_qf ..)

/-- A center witness and its four triangle witnesses are chosen together. -/
noncomputable def bindCenter (p : Matrix (Fin (n+1))) : Matrix (Fin n) :=
  let f : Fin (n+1) → Fin n ⊕ Unit := Fin.lastCases (.inr ()) Sum.inl
  ((Matrix.ofFormula _ (center_existential (.inr ()))).combine
    (p.rename f) true).bind

theorem holds_bindCenter (p : Matrix (Fin (n+1))) (G : SimpleGraph V)
    (x : Fin n → {a // Owner G a}) :
    (bindCenter p).Holds G (Subtype.val ∘ x) ↔
      ∃ a : {a // Owner G a}, p.Holds G (Subtype.val ∘ Fin.snoc x a) := by
  let := model G
  let f : Fin (n+1) → Fin n ⊕ Unit := Fin.lastCases (.inr ()) Sum.inl
  have eq (z : Unit → V) (h : Owner G (z ())) :
      Sum.elim (Subtype.val ∘ x) z ∘ f = Subtype.val ∘ Fin.snoc x ⟨z (), h⟩ := by
    funext i
    cases i using Fin.lastCases with
    | last => simp [f]
    | cast i => simp [f]
  simp only [bindCenter, Matrix.holds_bind, Matrix.holds_and, Matrix.holds_ofFormula,
    realize_center, Sum.elim_inr, Matrix.holds_rename]
  constructor
  · rintro ⟨z, hz, hp⟩
    exact ⟨⟨z (), hz⟩, (eq z hz) ▸ hp⟩
  · rintro ⟨a, ha⟩
    exact ⟨fun _ => a.val, a.property, (eq (fun _ => a.val) a.property).symm ▸ ha⟩

/-- Syntactic rules for compiling the existential part of an auxiliary axiom. -/
inductive Compiles : {n : ℕ} → L.BoundedFormula Empty n → Matrix (Fin n) → Prop
  | qf {n : ℕ} {φ : L.BoundedFormula Empty n} {p q} (h : Signed φ p q) : Compiles φ p
  | ex {n : ℕ} {φ : L.BoundedFormula Empty (n+1)} {p} (h : Compiles φ p) :
      Compiles φ.ex (bindCenter p)

theorem existential_matrix {φ : L.BoundedFormula Empty n} (h : φ.IsExistential) :
    ∃ p, Compiles φ p := by
  induction h with
  | of_isQF h =>
    obtain ⟨p, _, hp⟩ := qf_matrices h
    exact ⟨p, .qf hp⟩
  | ex _ ih => exact ⟨_, .ex ih.choose_spec⟩

theorem Compiles.holds {φ : L.BoundedFormula Empty n} {p} (h : Compiles φ p)
    (G : SimpleGraph V) (signs : Signs L G) (x : Fin n → {a // Owner G a}) :
    letI := decode L G
    p.Holds G (Subtype.val ∘ x) ↔ φ.Realize default x := by
  let := decode L G
  induction h with
  | qf h => exact (h.holds G signs x).1
  | ex _ ih =>
    rw [holds_bindCenter, BoundedFormula.realize_ex]
    exact exists_congr fun a => ih _

/-- The universal parameters of the auxiliary sentence are guarded by
center witnesses. The existential matrix binds its own center witnesses. -/
noncomputable def prenexSentence (φ : L.BoundedFormula Empty n) (h : φ.IsExistential) :
    lang.Sentence :=
  (centers n).rule (existential_matrix h).choose

theorem realize_prenexSentence (G : SimpleGraph V) (signs : Signs L G)
    (φ : L.BoundedFormula Empty n) (h : φ.IsExistential) :
    letI := model G
    V ⊨ prenexSentence φ h ↔ V ⊨ sentence φ.alls := by
  let := model G
  let := decode L G
  have own (a : V) : Owner G a ↔ ∃ x : {a // Owner G a}, a = x.val :=
    ⟨fun h => ⟨⟨a, h⟩, rfl⟩, fun ⟨x, hx⟩ => hx.symm ▸ x.property⟩
  have ht := realize_sentence Subtype.val_injective own (fun _ _ => Iff.rfl) φ.alls
  rw [prenexSentence, realize_center_rule, ht, Sentence.Realize, BoundedFormula.realize_alls]
  have rep := (existential_matrix h).choose_spec.holds G signs
  constructor
  · intro p x
    exact (rep x).mp (p _ (fun i => (x i).property))
  · intro p v hv
    let x : Fin n → {a // Owner G a} := fun i => ⟨v i, hv i⟩
    exact (rep x).mpr (p x)

/-- Replace exclusivity by totality and absence of conflicts, and translate
each universal closure of an existential formula in the auxiliary theory. -/
noncomputable def prenexAxioms (S : L.Theory) : lang.Theory :=
  {σ | (∃ n, ∃ R : L.Relations n, σ = total R ∨ σ = noConflict R) ∨
    ∃ n, ∃ φ : L.BoundedFormula Empty n, ∃ h : φ.IsExistential,
      φ.alls ∈ S ∧ σ = prenexSentence φ h}

theorem prenexAxioms_forall_exists {S : L.Theory} {σ : lang.Sentence}
    (h : σ ∈ prenexAxioms S) :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls := by
  rcases h with ⟨n, R, rfl | rfl⟩ | ⟨n, φ, h, _, rfl⟩
  · exact Matrix.rule_forall_exists _ _
  · exact Matrix.rule_forall_exists _ _
  · exact Matrix.rule_forall_exists _ _

/-- On any simple graph these universal-existential sentences give
exactly T2. No triangle laws or assumptions on the decoded domain are used. -/
theorem prenexAxioms_iff (S : L.Theory)
    (syntaxS : ∀ {σ : L.Sentence}, σ ∈ S →
      ∃ k, ∃ ψ : L.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls)
    (G : SimpleGraph V) :
    letI := model G
    V ⊨ prenexAxioms S ↔ V ⊨ axioms S := by
  let := model G
  rw [Theory.model_iff, Theory.model_iff]
  constructor
  · intro hp
    have signs : Signs L G := fun {n} R => (realize_exclusive_rules G R).mp
      ⟨hp _ (.inl ⟨n, R, .inl rfl⟩), hp _ (.inl ⟨n, R, .inr rfl⟩)⟩
    intro σ hσ
    rcases hσ with ⟨_, R, rfl⟩ | ⟨φ, hφ, rfl⟩
    · exact signs R
    · obtain ⟨k, ψ, hψ, rfl⟩ := syntaxS hφ
      exact (realize_prenexSentence G signs ψ hψ).mp (hp _ (.inr ⟨k, ψ, hψ, hφ, rfl⟩))
  · intro h
    have signs : Signs L G := fun {n} R => h _ (.inl ⟨n, R, rfl⟩)
    intro σ hσ
    rcases hσ with ⟨n, R, rfl | rfl⟩ | ⟨k, ψ, hψ, mem, rfl⟩
    · exact ((realize_exclusive_rules G R).mpr (signs R)).1
    · exact ((realize_exclusive_rules G R).mpr (signs R)).2
    · exact (realize_prenexSentence G signs ψ hψ).mpr (h _ (.inr ⟨_, mem, rfl⟩))

end VCSimpler.FO.TriangleGraph.T2
