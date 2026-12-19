module

public import VCSimpler.FO.AuxiliaryPrimeModel
public import VCSimpler.FO.AuxiliaryExceptionIso
public import VCSimpler.FO.TriangleThinness

/-! # The exceptional graph with cofinal thresholds and no near nodes -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeModel

open FirstOrder FirstOrder.Language
open TriangleGraph (NatModel Owner)
open Survival.Transport

variable {M N : Type} [lang.Structure M] [lang.Structure N]

private theorem ancestor_map (e : M ≃[lang] N) {i j : ℕ} {x y : M} (a : Ancestor i x j y) :
    Ancestor i (e x) j (e y) := by
  induction a with
  | refl hx => exact .refl ((unary e (SortTag.nodes i).symbol _).mpr hx)
  | step _ p ih => exact ih.step ((binary e (parentSymbol _) _ _).mpr p)

private theorem near_map (e : M ≃[lang] N) {i : ℕ} (h : NearLevel M i) : NearLevel N i := by
  obtain ⟨x,hx⟩ := h
  refine ⟨e x,?_⟩
  intro m hm
  obtain ⟨y,hy,a⟩ := hx m hm
  exact ⟨e y,(unary e (markSymbol m) y).mpr hy,ancestor_map e a⟩

theorem Candidate.map (a : Candidate M) (e : M ≃[lang] N) (B : Laws N) : Candidate N := by
  obtain ⟨A,c,named,miss⟩ := a
  refine ⟨B,cofinal e (l := A.order) B.order c,?_,fun i h => miss i (near_map e.symm h)⟩
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  obtain ⟨s,hx⟩ := named x
  exact ⟨s,(unary e s.symbol x).mpr hx⟩

theorem Candidate.noUnused (a : Candidate M) : Exceptional.unused M = ∅ := by
  ext x
  obtain ⟨s,h⟩ := a.choose_spec.2.1 x
  exact iff_of_false (fun u => u s h) id

theorem Candidate.iso [Countable M] [Countable N] (a : Candidate M) (b : Candidate N) :
    Nonempty (M ≃[lang] N) := by
  have eq : (Exceptional.unused M).encard = (Exceptional.unused N).encard := by
    simp [a.noUnused,b.noUnused]
  obtain ⟨A,c,_,miss⟩ := a
  obtain ⟨B,d,_,other⟩ := b
  refine Exceptional.isomorphic A B (fun h => miss 0 (h.2 0)) ?_ eq
  apply (orderPathCode_eq_iff _ _ _ _ _ _).mpr
  exact ⟨A.order.exists_thresholdIso B.order
    ((A.order.tailCase_empty_iff.mpr c).trans (B.order.tailCase_empty_iff.mpr d).symm),
    fun i => iff_of_false (miss i) (other i)⟩

def GraphCandidate {V : Type} (G : SimpleGraph V) : Prop :=
  letI := TriangleGraph.T2.decode lang G
  Candidate {x // Owner G x}

theorem Candidate.present [Countable M] (a : Candidate M) :
    ∃ G : NatModel graphTheory, GraphCandidate G.graph := by
  have sm : M ⊨ theory := (model_iff M).mpr a.choose
  let := infinite M sm
  obtain ⟨G,pr,g⟩ := TriangleGraph.present_model theory M sm
  obtain ⟨H,iso⟩ := graphTheory_on_nat G g
  let := TriangleGraph.T2.decode lang G
  let := TriangleGraph.T2.decode lang H.graph
  obtain ⟨e⟩ := present_iso pr
  obtain ⟨f⟩ := (graph_iso_iff G H.graph g H.satisfies).mp iso
  exact ⟨H,a.map (f.comp e) ((model_iff _).mp
    (TriangleGraph.decode_model theory H.graph H.satisfies).1)⟩

theorem exists_graph : ∃ G : NatModel graphTheory, GraphCandidate G.graph := by
  obtain ⟨I,h⟩ := exists_auxiliary
  exact Candidate.present (M := ℕ) h

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

theorem GraphCandidate.noUnused (a : GraphCandidate G) : unusedCount G = 0 := by
  let := TriangleGraph.T2.decode lang G
  change (Exceptional.unused {x // Owner G x}).encard = 0
  rw [Candidate.noUnused a,Set.encard_empty]

theorem GraphCandidate.noHeight (a : GraphCandidate G) : ¬ ∃ ξ, GraphHeight G ξ := by
  let := TriangleGraph.T2.decode lang G
  rintro ⟨_,L,_,p,path,_⟩
  obtain ⟨_,_,_,miss⟩ := a
  exact miss 0 ⟨p 0,path.near L.marks 0⟩

theorem GraphCandidate.iso [Countable V] [Countable W] (a : GraphCandidate G) (b : GraphCandidate H)
    (g : letI := HubFormulas.model G; V ⊨ graphTheory)
    (h : letI := HubFormulas.model H; W ⊨ graphTheory) :
    Nonempty (G ≃g H) := by
  let := TriangleGraph.T2.decode lang G
  let := TriangleGraph.T2.decode lang H
  exact (graph_iso_iff G H g h).mpr (Candidate.iso a b)


end VCSimpler.FO.Auxiliary.PrimeModel
