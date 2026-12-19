module

public import VCSimpler.FO.AuxiliaryComputablePresentation
public import VCSimpler.FO.TriangleEffectiveTestsLiteral
import TauCeti.Computability.Partrec.List

/-! # Recovering the auxiliary atomic diagram

Number the centers of a graph by a map `c`. To read an atomic instance on
the new copy, substitute the corresponding vertex numbers into the positive
triangle test. One query to the elementary diagram on a finite initial segment
of the vertices suffices, even when the arguments repeat.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Recovery

open FirstOrder FirstOrder.Language TriangleGraph
open TriangleGraph.Frame.Effective (Correct)
open TriangleGraph.EffectiveTests (literal codes_literal prim_literal)
open EffectiveDiagram (Atom key)
open scoped EffectiveSearch.Graph

/-- Interpret the relations of S on the numbered centers. -/
@[implicit_reducible] noncomputable def onCenters (G : SimpleGraph ℕ) (c : ℕ → ℕ) : lang.Structure ℕ :=
  letI := HubFormulas.model G
  { funMap := fun f => nomatch f
    RelMap := fun R x => (T2.literal R true).Realize (c ∘ x) }

variable {G : SimpleGraph ℕ} {c : ℕ → ℕ}

def Numbers (G : SimpleGraph ℕ) (c : ℕ → ℕ) :=
  Function.Injective c ∧ ∀ x, Owner G x ↔ ∃ n, x = c n

/-- Numbering the centers changes only the carrier of the decoded model. -/
noncomputable def iso (h : Numbers G c) :
    letI := onCenters G c
    letI := T2.decode lang G
    ℕ ≃[lang] {x // Owner G x} :=
  letI := onCenters G c
  letI := T2.decode lang G
  { toEquiv := Equiv.ofBijective (fun n => (⟨c n, (h.2 _).mpr ⟨n, rfl⟩⟩ : {x // Owner G x}))
      ⟨fun _ _ e => h.1 (congrArg Subtype.val e), fun x => by
        obtain ⟨n, hn⟩ := (h.2 x.val).mp x.property
        exact ⟨n, Subtype.ext hn.symm⟩⟩
    map_fun' := fun {_} f => nomatch f
    map_rel' := by intros; rfl }

theorem model (h : Numbers G c) (m : letI := HubFormulas.model G; ℕ ⊨ graphTheory) :
    letI := onCenters G c
    ℕ ⊨ theory := by
  let := onCenters G c
  let := T2.decode lang G
  exact (StrongHomClass.elementarilyEquivalent (iso h)).theory_model_iff.mpr
    (decode_model theory G m).1

/-- The first coordinate counts the vertex names used by the graph formula. -/
def query (c : ℕ → ℕ) (a : Atom) : ℕ × ℕ :=
  let xs := a.2.map c
  let n := xs.sum + 1
  (n, literal n true (a.1, xs))

theorem query_spec {d : ℕ × ℕ → Bool}
    (ok : ∀ n (φ : GraphValidity.Form n), letI := HubFormulas.model G
      d (n, φ.code) = true ↔ φ.Realize default Fin.val) :
    letI := onCenters G c
    Correct (fun a => d (query c a) = true) := by
  let := HubFormulas.model G
  intro k R x
  let xs := List.ofFn (c ∘ x)
  let n := xs.sum + 1
  let u : Fin k → Fin n := fun i =>
    ⟨c (x i), Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩))⟩
  obtain ⟨φ, eq, good⟩ := codes_literal R true u
  have he : query c (key (Function.Embedding.refl ℕ) ⟨k, R⟩ x) = (n, φ.code) := by
    rw [eq, query, key, List.map_ofFn]
    rfl
  dsimp only
  rw [he, ok]
  exact Iff.trans (a := φ.Realize default Fin.val) (by
    exact iff_of_eq (congrArg (fun v => φ.Realize v Fin.val) (Subsingleton.elim _ _)))
    (good ℕ G Fin.val)

variable {ι : Type} [Primcodable ι]

open Computable in
theorem computable_query {c : ι → ℕ → ℕ} (hc : Computable₂ c) :
    Computable₂ fun i => query (c i) := by
  have xs : Computable fun p : ι × Atom => p.2.2.map (c p.1) :=
    list_map (snd.comp snd) (hc.comp (fst.comp fst) snd).to₂
  have n := (Primrec.succ.comp (Primrec.list_sum (Primrec.id (α := List ℕ)))).to_comp.comp xs
  have q : Primrec fun p : ℕ × Atom => literal p.1 true p.2 :=
    prim_literal .fst (.const true) .snd
  exact (n.pair (q.to_comp.comp (n.pair ((fst.comp snd).pair xs)))).to₂

end VCSimpler.FO.Auxiliary.Recovery
