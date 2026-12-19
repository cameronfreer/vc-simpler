module

public import VCSimpler.FO.FaceStageUnion
public import VCSimpler.FO.FaceStageExtend
public import VCSimpler.FO.FaceStageEnd
public import VCSimpler.FO.FaceRouteHeight
import Mathlib.Order.Zorn

/-! # Realizing all finite requests over the prescribed path

Each stage uses at most two copies of the original infinite carrier.
A maximal stage realizes every request. Installing the marks about
the original branch then yields the desired first-order model.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight
open FirstOrder FirstOrder.Language FacePool.Levels
open scoped Classical
noncomputable section

variable {A : Type} [lang.Structure A] {p : ℕ → A} {slot : Job (A ⊕ A) ↪ A}

open Cardinal

/-- The extension has exactly the original cardinality. On the original
path no infinite run can stay outside the original carrier forever. -/
theorem extend_seed [Infinite A] (l : LocalLaws A) (hp : MarkedPath p)
    (old : ∀ h, FiniteLaws h A MapBlockLaws)
    (b : ∀ n [NeZero n], Births n (p n) Set.univ)
    {J : Type} (tags : ∀ i [NeZero i], Tags i (p i) Set.univ J) :
    ∃ (M : Type) (_ : lang.Structure M) (_ : DecidableEq M) (f : A ↪[lang] M),
      Laws M ∧ #M = #A ∧ (∀ x : M, InOrder x → x ∈ Set.range f) ∧
        ∃ d : M → Ordinal.{0}, Descends (f ∘ p) (Set.range f) d := by
  obtain ⟨slot⟩ := slots A
  let _ : Nonempty (Tower p slot) := ⟨Tower.start p slot l.order old b⟩
  obtain ⟨T,hT⟩ := zorn_le_nonempty (α := Tower p slot) Tower.upper
  have size : #T.M = #A := by
    refine le_antisymm ((mk_le_of_injective T.addr.injective).trans ?_)
      (mk_le_of_injective T.seed.injective)
    rw [mk_sum,lift_id,add_eq_self (aleph0_le_mk A)]
  obtain ⟨s,f,L,order,down⟩ := T.mark l hp (T.extension hT old tags)
  let _ := s
  exact ⟨T.M,s,T.dec,f,L,size,order,T.d,down⟩

end
end VCSimpler.FO.Auxiliary.FaceWeight

namespace VCSimpler.FO.FacePool.Levels
open FirstOrder Cardinal Ordinal Auxiliary TriangleGraph TriangleGraph.Wide
open scoped Classical ENat

variable {G X V : Type} [DecidableEq G] [DecidableEq X]
  {F : Unsigned.FaceFamily G X} {e : G ↪ (ℕ → Fin 2)}

/-- Realize any represented family of faces on an infinite set of
generators, with the full system preserved up to isomorphism. -/
theorem realize_faces [Infinite G] (L : Levels F e) (room : #G ≤ #V) (k : ℕ∞) :
    ∃ H : SimpleGraph V, (letI := HubFormulas.model H; V ⊨ graphTheory) ∧
      unusedCount H = k ∧ RealizesOn H F.atlas.system ∧ (Uncountable V → Rigid H) := by
  let _ := L.seed
  have sz := Placed.base_card G
  let _ : Infinite (Base G) := aleph0_le_mk_iff.mp ((aleph0_le_mk G).trans sz.ge)
  obtain ⟨M,str,dec,f,l,size,ord,d,D⟩ :=
    FaceWeight.extend_seed L.placed.localLaws L.placed.path L.placed.finite
      L.placed.birth L.placed.tags
  exact graph_of_extension f L.placed l D ord ((size.trans sz).trans_le room) k

end VCSimpler.FO.FacePool.Levels
