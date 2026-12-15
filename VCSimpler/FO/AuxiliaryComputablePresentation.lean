module

public import VCSimpler.FO.TriangleComputeNumbering
public import VCSimpler.FO.TriangleComputeReports
public import VCSimpler.FO.TriangleComputeUniform
public import VCSimpler.FO.AuxiliaryPrimeEffectiveLimit

/-! # A uniform graph presentation of a computable auxiliary structure

The vertices are the natural numbers. The centers, which carry the original
structure, have even numbers. No oracle for the theory or the elementary
diagram is used.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language TriangleGraph TriangleGraph.Frame.Effective
open EffectiveDiagram (Atom)

/-- Use the same numbering of centers for every atomic diagram. -/
def centerNumber : ℕ → ℕ := number.symm ∘ Sum.inl

theorem primrec_centerNumber : Primrec centerNumber :=
  prim_number_symm.comp Primrec.sumInl

/-- The operator is defined even for inputs which do not satisfy S. -/
noncomputable def graphOfDiagram (A : Atom → Prop) : SimpleGraph ℕ :=
  numbered (presentation (accept A))

namespace GraphQueries

open EffectiveTests (answer accepts primrec_answer primrec_accepts)
open Primrec

def endpoints (p : ℕ × ℕ) := (number p.1, number p.2)

private theorem prim_endpoints : Primrec endpoints :=
  (prim_number.comp fst).pair (prim_number.comp snd)

/-- Which atomic questions can affect this edge? The list depends only on its endpoints. -/
def atoms (p : ℕ × ℕ) : List Atom :=
  (questions (endpoints p)).filterMap fun l => (answer l).map Prod.snd

theorem prim_atoms : Primrec atoms :=
  listFilterMap (prim_questions.comp prim_endpoints)
    (option_map (primrec_answer.comp snd) (snd.comp snd).to₂).to₂

/-- Evaluate adjacency from the list of true atoms. -/
def edge (p : ℕ × ℕ) (t : List Atom) : Prop :=
  evaluate ((questions (endpoints p)).filter (accepts t), endpoints p)

theorem prim_edge : PrimrecRel edge := by
  have keep : PrimrecRel fun l t => accepts t l = true :=
    Primrec.eq.comp (primrec_accepts.comp snd fst) (const true)
  have hk : Primrec₂ fun (ls : List (List ℕ)) t => ls.filter (accepts t) :=
    keep.listFilter.of_eq fun l t => by simp
  exact prim_evaluate.comp ((hk.comp (prim_questions.comp (prim_endpoints.comp fst)) snd).pair
    (prim_endpoints.comp fst))

/-- Only the listed atoms must be correct. All other table entries may be arbitrary. -/
theorem edge_iff {A : Atom → Prop} {p : ℕ × ℕ} {t : List Atom}
    (ok : ∀ d ∈ atoms p, d ∈ t ↔ A d) :
    edge p t ↔ (graphOfDiagram A).Adj p.1 p.2 := by
  apply evaluate_table (P := accept A) (v := endpoints p)
    (t := (questions (endpoints p)).filter (accepts t))
  intro l hl
  rw [List.mem_filter, and_iff_right hl]
  unfold accepts accept
  cases e : answer l with
  | none => simp
  | some pair =>
    obtain ⟨b,d⟩ := pair
    have hd : d ∈ atoms p := List.mem_filterMap.mpr ⟨l, hl, by simp [e]⟩
    cases b <;> simp [ok d hd]
    exact Bool.eq_false_iff.trans (not_congr ((EffectiveDiagram.holds_iff t d).trans (ok d hd)))

end GraphQueries

open Computable in
/-- One computation works uniformly for any computably indexed family of inputs. -/
theorem graphOfDiagram_uniform {ι : Type*} [Primcodable ι] {A : ι → Atom → Prop}
    (h : ComputablePred fun p : ι × Atom => A p.1 p.2) :
    ComputablePred fun p : ι × ℕ × ℕ => (graphOfDiagram (A p.1)).Adj p.2.1 p.2.2 := by
  have cp := computable_presentation (P := fun i => accept (A i)) (computable_accept_family h)
  have reindex : Computable fun p : ι × ℕ × ℕ => (p.1, number p.2.1, number p.2.2) :=
    fst.pair ((prim_number.to_comp.comp (fst.comp snd)).pair (prim_number.to_comp.comp (snd.comp snd)))
  obtain ⟨f, hf, eq⟩ := ComputablePred.computable_iff.mp cp
  exact ComputablePred.computable_iff.mpr ⟨_, hf.comp reindex, funext fun p =>
    congrFun eq (p.1, number p.2.1, number p.2.2)⟩

theorem graphOfDiagram_computable {A : Atom → Prop} (h : ComputablePred A) :
    PrimeEffective.ComputableAdjacency (graphOfDiagram A) := by
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.mp h
  have family := graphOfDiagram_uniform (ι := Unit) (A := fun _ d => f d = true)
    (ComputablePred.computable_iff.mpr ⟨_, hf.comp Computable.snd, rfl⟩)
  obtain ⟨g, hg, eq⟩ := ComputablePred.computable_iff.mp family
  exact ComputablePred.computable_iff.mpr
    ⟨_, hg.comp ((Computable.const ()).pair .id), funext fun p => congrFun eq ((), p)⟩

section Semantics

-- The input structure on ℕ is a parameter of the theorem.
set_option linter.concreteInstances false

variable [lang.Structure ℕ] {A : Atom → Prop}

theorem graphOfDiagram_presents (h : Correct A) :
    Presents (graphOfDiagram A) centerNumber (reports lang ℕ) := by
  have agree : reports lang ℕ = allowed (accept A) :=
    funext fun k => funext fun c => propext (reports_iff_accept h k c)
  rw [agree]
  exact numbered_presents (presents (accept A))

/-- Lemma 3.1, effective direction. A computable atomic diagram of an S-model
on ℕ gives a computable model of T on ℕ presenting that very structure. -/
theorem computable_graph_presentation (h : ℕ ⊨ theory) (correct : Correct A)
    (computable : ComputablePred A) :
    PrimeEffective.ComputableAdjacency (graphOfDiagram A) ∧
    Presents (graphOfDiagram A) centerNumber (reports lang ℕ) ∧
    letI := HubFormulas.model (graphOfDiagram A)
    ℕ ⊨ graphTheory :=
  ⟨graphOfDiagram_computable computable, graphOfDiagram_presents correct,
    ((graphOfDiagram_presents correct).model_iff theory).mpr h⟩

end Semantics

end VCSimpler.FO.Auxiliary
