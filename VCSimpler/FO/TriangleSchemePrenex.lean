module

public import VCSimpler.FO.TrianglePrenex
public import VCSimpler.FO.TriangleTheory
import Mathlib.ModelTheory.Skolem

/-! # Universal-existential sentences for T3

A ready request must have either a pair of fresh tips or a completed test
with the wrong sign. Both alternatives have finite existential witnesses.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open FirstOrder FirstOrder.Language HubFormulas

variable {α β V : Type} {n k : ℕ}

namespace T2.Matrix

/-- Collect one set of witnesses for each conjunct. -/
noncomputable def all [Finite β] (p : β → Matrix α) : Matrix α where
  Vars := Σ i, (p i).Vars
  body := Formula.iInf fun i => Formula.relabel (Sum.map id (Sigma.mk i)) (p i).body
  qf := all_qf fun i => rename_qf (p i).qf _

theorem holds_all [Finite β] (p : β → Matrix α) (G : SimpleGraph V) (v : α → V) :
    (all p).Holds G v ↔ ∀ i, (p i).Holds G v := by
  let := model G
  simp only [Holds, all, Formula.realize_iInf, Formula.realize_relabel,
    Sum.elim_comp_map, Function.comp_id]
  constructor
  · exact fun ⟨w, h⟩ i => ⟨_, h i⟩
  · intro h
    choose w hw using h
    exact ⟨fun a => w a.1 a.2, hw⟩

end T2.Matrix

namespace Scheme

open TrianglePattern TestFormula

local instance (i j : Fin k) : Decidable (Single i j) := by
  unfold Single
  infer_instance

theorem requireIf_qf (p : Prop) [Decidable p] {φ : lang.Formula α} (h : φ.IsQF) :
    (requireIf p φ).IsQF := by
  unfold requireIf
  split
  · exact h
  · exact BoundedFormula.IsQF.top

theorem distinctCenters_qf (c : Fin k → α) : (distinctCenters c).IsQF :=
  all_qf fun _ => all_qf fun _ => requireIf_qf _ (eq_qf ..).not

theorem rowLinks_qf (single : Prop) [Decidable single] (p q : α → lang.Formula α)
    (hp : ∀ z, (p z).IsQF) (hq : ∀ z, (q z).IsQF) (x y : α) :
    (rowLinks single p q x y).IsQF := by
  simp only [rowLinks]
  split <;> repeat' first
    | apply BoundedFormula.IsQF.sup
    | apply BoundedFormula.IsQF.inf
    | apply BoundedFormula.IsQF.not
    | exact hp _
    | exact hq _

theorem linksFormula_qf (single : Prop) [Decidable single] (a b x y : α) :
    (linksFormula single a b x y).IsQF :=
  rowLinks_qf single (edge a) (edge b) (edge_qf a) (edge_qf b) x y

/-- The only extra witnesses on an old triangle certify its center. -/
noncomputable def oldMatrix (d : Fin n → α) (A B : Set (Fin n))
    (single : Prop) [Decidable single] (z x y : α) : T2.Matrix α :=
  let tips := T2.Matrix.pure _ ((inRow_qf d Set.univ x).inf (inRow_qf d Set.univ y))
  let center := T2.Matrix.ofFormula _ (T2.center_existential z)
  let links := rowLinks_qf single (inRow d A) (inRow d B) (inRow_qf d A) (inRow_qf d B) x y
  let rest := T2.Matrix.pure _ ((T1.tri_qf z x y).inf links)
  tips.combine (center.combine rest true) true

theorem holds_oldMatrix (G : SimpleGraph V) (w : α → V) (d : Fin n → α) (A B : Set (Fin n))
    (single : Prop) [Decidable single] (z x y : α) :
    letI := model G
    (oldMatrix d A B single z x y).Holds G w ↔ (oldTriangle d A B single z x y).Realize w := by
  let := model G
  simp only [oldMatrix, oldTriangle, T2.Matrix.holds_and, T2.Matrix.holds_pure,
    T2.Matrix.holds_ofFormula, Formula.realize_inf, and_assoc]

noncomputable def oldAt (i j : Fin k) (d : Fin n → α) (A B : Set (Fin n)) (z x y : α) :
    T2.Matrix α :=
  if j ≠ i then oldMatrix d A B (Single i j) z x y else T2.Matrix.pure ⊤ .top

theorem holds_oldAt (G : SimpleGraph V) (w : α → V) (i j : Fin k) (d : Fin n → α)
    (A B : Set (Fin n)) (z x y : α) :
    letI := model G
    (oldAt i j d A B z x y).Holds G w ↔
      (requireIf (j ≠ i) (oldTriangle d A B (Single i j) z x y)).Realize w := by
  let := model G
  by_cases e : j ≠ i <;> simp [oldAt, requireIf, e, holds_oldMatrix, T2.Matrix.holds_pure]

/-- Witness the two lists of old tips and the centers of the old triangles,
using the two proposed rows for every pair involving position i. -/
noncomputable def newTestMatrix (o : α) (d : Fin n → α) (A B : Set (Fin n))
    (i : Fin k) (c : Fin k → α) : T2.Matrix α :=
  let a (j : Fin k) : α ⊕ (Fin k ⊕ Fin k) := .inr (.inl j)
  let b (j : Fin k) : α ⊕ (Fin k ⊕ Fin k) := .inr (.inr j)
  let old := T2.Matrix.all fun j =>
    oldAt i j (Sum.inl ∘ d) A B (.inl (c j)) (a j) (b j)
  let pairs := T2.Matrix.pure _ (all_qf fun j : Fin k => all_qf fun l : Fin k =>
    requireIf_qf (j ≠ i ∧ l ≠ i ∧ j ≠ l)
      (linksFormula_qf (Single j l) (a j) (b j) (a l) (b l)))
  let args := T2.Matrix.pure _ ((distinctCenters_qf c).inf (eq_qf (c i) o))
  args.combine (old.combine pairs true).bind true

theorem holds_newTestMatrix (G : SimpleGraph V) (w : α → V) (o : α) (d : Fin n → α)
    (A B : Set (Fin n)) (i : Fin k) (c : Fin k → α) :
    letI := model G
    (newTestMatrix o d A B i c).Holds G w ↔ (newTest o d A B i c).Realize w := by
  let := model G
  simp only [newTestMatrix, newTest, T2.Matrix.holds_and, T2.Matrix.holds_pure,
    T2.Matrix.holds_bind, T2.Matrix.holds_all, holds_oldAt,
    Formula.realize_inf, Formula.realize_iExs, Formula.realize_iInf, and_assoc]

open TestIndices

variable (L : Language.{0,0}) [∀ n, Countable (L.Relations n)]

local instance (k : ℕ) : Subsingleton {a : Atom L // a.size = k} :=
  ⟨fun a b => Subtype.ext (Atom.size_injective L (a.property.trans b.property.symm))⟩

/-- A size used by no atom has no rejection witness. For a used size we
ask for the opposite sign of its atom on the designated argument slots. -/
noncomputable def reject (k : ℕ) : T2.Matrix (Fin k) :=
  T2.Matrix.any fun a : {a : Atom L // a.size = k} =>
    let ix := Fin.castLE (a.val.arity_le_size.trans_eq a.property) ∘ a.val.slots
    (T2.literalMatrix a.val.symbol (!a.val.sign)).rename ix

theorem holds_reject (G : SimpleGraph V) (signs : T2.Signs L G)
    (c : Fin k → V) (own : ∀ i, Owner G (c i)) :
    (reject L k).Holds G c ↔ ¬ answers L G k c := by
  let := model G
  unfold reject
  rw [T2.Matrix.holds_any_of]
  case fill =>
    rintro ⟨a, _⟩
    have six : 6 ≤ k := a.val.six_le_size.trans_eq a.property
    exact ⟨c ⟨0, lt_of_lt_of_le (by decide : 0 < 6) six⟩⟩
  simp only [T2.Matrix.holds_rename, T2.holds_literal, answers, allow,
    Formula.realize_iInf, not_forall]
  refine exists_congr fun a => ?_
  let ix := Fin.castLE (a.val.arity_le_size.trans_eq a.property) ∘ a.val.slots
  have hs := (T2.realize_exclusive G a.val.symbol).mp (signs _) (c ∘ ix)
    (fun j => own (ix j))
  cases e : a.val.sign with
  | false => simp only [Bool.not_false, Bool.false_eq_true, ite_false,
      Formula.realize_not, Formula.realize_relabel, not_not]
  | true =>
    simp only [Bool.not_true, ite_true, Formula.realize_relabel]
    exact not_not.symm.trans (not_congr hs).symm

/-- The failed check records the centers, the old triangles completing
the test, and a witness for the opposite literal. -/
noncomputable def failureAt (o : α) (d : Fin n → α) (A B : Set (Fin n)) (i : Fin k) :
    T2.Matrix α :=
  let test := newTestMatrix (.inl o) (Sum.inl ∘ d) A B i Sum.inr
  (test.combine ((reject L k).rename Sum.inr) true).bind

theorem holds_failureAt (G : SimpleGraph V) (signs : T2.Signs L G)
    (w : α → V) (o : α) (ho : Owner G (w o)) (d : Fin n → α) (A B : Set (Fin n))
    (i : Fin k) :
    letI := model G
    (failureAt L o d A B i).Holds G w ↔ ¬ (checkAt L o d A B i).Realize w := by
  let := model G
  simp only [failureAt, T2.Matrix.holds_bind, T2.Matrix.holds_and, holds_newTestMatrix,
    T2.Matrix.holds_rename, realize_newTest, Sum.elim_comp_inr, Sum.elim_inl,
    ← Function.comp_assoc, Sum.elim_comp_inl, realize_checkAt, not_forall, exists_prop]
  refine exists_congr fun c => and_congr_right fun h => ?_
  exact holds_reject L G signs c (h.owners ho)

/-- Use precisely the lengths indexed by the bounded conjunction in T3. -/
noncomputable def failure (o : α) (d : Fin n → α) (A B : Set (Fin n)) : T2.Matrix α :=
  T2.Matrix.any fun j : Fin (n+2) =>
    if 6 ≤ j.val then T2.Matrix.any (failureAt L o d A B (k := j.val))
    else T2.Matrix.pure ⊥ BoundedFormula.isQF_bot

theorem holds_failure (G : SimpleGraph V) (signs : T2.Signs L G)
    (w : α → V) (o : α) (ho : Owner G (w o)) (d : Fin n → α) (A B : Set (Fin n)) :
    letI := model G
    (failure L o d A B).Holds G w ↔ ¬ (checks L o d A B).Realize w := by
  let := model G
  have : Nonempty V := ⟨w o⟩
  rw [failure, T2.Matrix.holds_any, checks, Formula.realize_iInf, not_forall]
  refine exists_congr fun j => ?_
  by_cases h : 6 ≤ j.val
  · simp only [h, ite_true, T2.Matrix.holds_any, Formula.realize_iInf, not_forall,
      holds_failureAt L G signs w o ho]
  · simp [h, T2.Matrix.holds_pure]

/-- Move all readiness witnesses into the universal block. The existential
block witnesses a failed check or supplies the requested two tips. -/
noncomputable def prenexRequest (A B : Set (Fin n)) : lang.Sentence :=
  let o : Empty ⊕ (Unit ⊕ Fin n) := .inr (.inl ())
  let d (i : Fin n) : Empty ⊕ (Unit ⊕ Fin n) := .inr (.inr i)
  let prem := T2.Matrix.ofFormula _ (ready_existential o d A B)
  let tips := T2.Matrix.ofFormula _ (answer_existential o d A B)
  prem.rule ((failure L o d A B).combine tips false)

theorem prenexRequest_forall_exists (A B : Set (Fin n)) :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧
      prenexRequest L A B = ψ.alls :=
  T2.Matrix.rule_forall_exists _ _

private theorem all_empty_sum (P : (Empty ⊕ α → V) → Prop) :
    (∀ w, P w) ↔ ∀ v, P (Sum.elim default v) := by
  refine ⟨fun h v => h _, fun h w => ?_⟩
  have eq : Sum.elim (default : Empty → V) (w ∘ Sum.inr) = w := by
    funext i
    rcases i with i | i
    · exact Empty.elim i
    · rfl
  exact eq ▸ h (w ∘ Sum.inr)

theorem realize_prenexRequest (G : SimpleGraph V) (signs : T2.Signs L G)
    (A B : Set (Fin n)) :
    letI := model G
    V ⊨ prenexRequest L A B ↔ V ⊨ request L A B := by
  let := model G
  let o : Empty ⊕ (Unit ⊕ Fin n) := .inr (.inl ())
  let d (i : Fin n) : Empty ⊕ (Unit ⊕ Fin n) := .inr (.inr i)
  rw [prenexRequest, T2.Matrix.realize_rule_of _ _ G (fun f _ => ⟨fun _ => f (.inl o)⟩),
    all_empty_sum, request, Sentence.Realize, Formula.realize_iAlls]
  refine forall_congr' fun v => ?_
  have : Nonempty V := ⟨v (.inl ())⟩
  let w := Sum.elim (default : Empty → V) v
  rw [T2.Matrix.holds_ofFormula, Formula.realize_imp]
  refine imp_congr_right fun h => ?_
  have ho := ((realize_ready G w o d A B).mp h).1
  rw [T2.Matrix.holds_or, T2.Matrix.holds_ofFormula, holds_failure L G signs w o ho,
    Formula.realize_imp]
  exact imp_iff_not_or.symm

noncomputable def prenexAxioms : lang.Theory :=
  {σ | ∃ n, ∃ A B : Set (Fin n), σ = prenexRequest L A B}

theorem prenexAxioms_forall_exists {σ : lang.Sentence} (h : σ ∈ prenexAxioms L) :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls := by
  obtain ⟨n, A, B, rfl⟩ := h
  exact prenexRequest_forall_exists L A B

/-- The original bounded requests and the prenex requests agree as soon
as the two signs are complementary on tuples of centers. -/
theorem prenexAxioms_iff (G : SimpleGraph V) (signs : T2.Signs L G) :
    letI := model G
    V ⊨ prenexAxioms L ↔ V ⊨ axioms L := by
  let := model G
  rw [Theory.model_iff, Theory.model_iff]
  constructor
  · rintro h _ ⟨n, A, B, rfl⟩
    exact (realize_prenexRequest L G signs A B).mp (h _ ⟨n, A, B, rfl⟩)
  · rintro h _ ⟨n, A, B, rfl⟩
    exact (realize_prenexRequest L G signs A B).mpr (h _ ⟨n, A, B, rfl⟩)

/-- Under T1 and the sign clauses of T2 the new scheme expresses T3. -/
theorem prenex_model_iff (G : SimpleGraph V) (law : Laws G) (signs : T2.Signs L G) :
    letI := model G
    V ⊨ prenexAxioms L ↔ T3 G (answers L G) :=
  (prenexAxioms_iff L G signs).trans (model_iff L G law)

end Scheme

variable {L : Language.{0,0}} [∀ n, Countable (L.Relations n)] [L.IsRelational]
  (S : L.Theory)

theorem T2.signs_of_model (G : SimpleGraph V) :
    letI := model G
    V ⊨ T2.axioms S → T2.Signs L G := by
  let := model G
  rw [Theory.model_iff]
  intro h n R
  exact h _ (.inl ⟨n, R, rfl⟩)

/-- In a T2 model the prenex scheme is equivalent to the original T3
sentences, without any further assumption on the auxiliary theory. -/
theorem Scheme.prenexAxioms_iff_of_T2 (G : SimpleGraph V) :
    letI := model G
    V ⊨ T2.axioms S → (V ⊨ Scheme.prenexAxioms L ↔ V ⊨ Scheme.axioms L) :=
  fun h => Scheme.prenexAxioms_iff L G (T2.signs_of_model S G h)

/-- A theory in the single adjacency relation with both translated
schemes in universal-existential form. -/
noncomputable def prenexTheory : lang.Theory :=
  simpleAxioms ∪ T1 ∪ T2.prenexAxioms S ∪ Scheme.prenexAxioms L

theorem prenexTheory_forall_exists {σ : lang.Sentence} (h : σ ∈ prenexTheory S) :
    ∃ k, ∃ ψ : lang.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls := by
  rcases h with (((h | h) | h) | h)
  · exact simpleAxioms_forall_exists h
  · exact T1_forall_exists h
  · exact T2.prenexAxioms_forall_exists h
  · exact Scheme.prenexAxioms_forall_exists L h

variable (syntaxS : ∀ {σ : L.Sentence}, σ ∈ S →
  ∃ k, ∃ ψ : L.BoundedFormula Empty k, ψ.IsExistential ∧ σ = ψ.alls)
include syntaxS

/-- The universal-existential graph theory expresses the original graph
laws with the same decoding and the same extension property. -/
theorem prenexTheory_model_iff (G : SimpleGraph V) :
    letI := model G
    V ⊨ prenexTheory S ↔ Laws G ∧ V ⊨ T2.axioms S ∧ T3 G (Scheme.answers L G) := by
  let := model G
  rw [prenexTheory, Theory.model_union_iff, Theory.model_union_iff, Theory.model_union_iff,
    model_T1_iff, and_iff_right (model_simpleAxioms G), and_assoc,
    T2.prenexAxioms_iff S syntaxS G]
  exact and_congr_right fun law => and_congr_right fun h =>
    Scheme.prenex_model_iff L G law (T2.signs_of_model S G h)

private theorem prenexTheory_iff_small (V : Type) [M : lang.Structure V] :
    V ⊨ prenexTheory S ↔ V ⊨ theory S := by
  by_cases h : V ⊨ simpleAxioms
  · obtain ⟨G, eq⟩ := exists_graph_model V h
    subst M
    exact (prenexTheory_model_iff S syntaxS G).trans (model_iff S G).symm
  · simp only [prenexTheory, theory, Theory.model_union_iff, h, false_and]

/-- Agreement as theories holds for arbitrary adjacency structures, also
in larger universes, by passing to a small elementary substructure. -/
theorem prenexTheory_iff (M : Type*) [lang.Structure M] :
    M ⊨ prenexTheory S ↔ M ⊨ theory S := by
  obtain ⟨U, small⟩ := exists_small_elementarySubstructure lang M
  let e := equivShrink.{0} U
  let : lang.Structure (Shrink.{0} U) := e.inducedStructure
  let i : Shrink.{0} U ↪ₑ[lang] M :=
    U.subtype.comp e.inducedStructureEquiv.symm.toElementaryEmbedding
  exact (i.theory_model_iff _).symm.trans
    ((prenexTheory_iff_small S syntaxS _).trans (i.theory_model_iff _))

end VCSimpler.FO.TriangleGraph
