module

public import VCSimpler.FO.FaceUnionLabels

/-! # Completed faces in common point coordinates

Each face uses its own finite set of natural numbers for the pieces.
The code of a piece is independent of this local numbering.
-/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary
open Finset UnsignedCode System.LinearLabels SupportGrade SupportRow Union.Rounds
open scoped Classical
noncomputable section

variable {X J : Type} [DecidableEq X] [LinearOrder J] {n m : ℕ}

/-- A completed face with named pieces. Point labels outside the
carrier and codes outside the ideal are irrelevant. -/
structure Patch (X J : Type) [DecidableEq X] [LinearOrder J] where
  T : Diagram ℕ X
  I : Finset ℕ
  n : ℕ
  f : Fin n ↪ X
  mark : X → Mark J
  code : ℕ → X
  inj : Set.InjOn code ↑I
  points : univ.map f = T.carrier I
  ready : T.Ready
  legal : (labels (mark ∘ f) f).OnCells T
  done : Completed T (labels (mark ∘ f) f) I

namespace Patch

variable (p : Patch X J)

abbrev pts := p.T.carrier p.I
abbrev tags := p.I.image p.code
abbrev history := labels (p.mark ∘ p.f) p.f

theorem ideal : p.T.Ideal p.I := p.done.retained.ideal
theorem whole : p.T.data.part p.pts := p.done.retained.part

theorem empty : p.T.data.part ∅ := by
  obtain ⟨m,e,_,adm⟩ := p.done.admitted
  have a : p.T.data.part ((∅ : Finset (Fin m)).map e) := adm.laws.empty
  rwa [map_empty] at a

/-- All data of this face agree with their copies in a larger diagram. -/
structure Inside (U : Diagram ℕ X) (M : Records X J) (e : ℕ ↪ ℕ) : Prop where
  cell : ∀ u ∈ p.I, p.T.cell u = U.cell (e u)
  pred : ∀ u ∈ p.I, (p.T.pred u).map e = U.pred (e u)
  same : Union.SameOn p.T.data U.data p.pts
  rounds : Coincide p.history M p.pts

variable {p} {U : Diagram ℕ X} {M : Records X J} {e : ℕ ↪ ℕ}

theorem Inside.maps (h : p.Inside U M e) :
    FaceTransport.Maps p.T U p.I e (Function.Embedding.refl X) := by
  refine ⟨p.ideal,h.pred,fun i hi => by rw [map_refl,h.cell _ hi],?_⟩
  intro i hi B sub
  rw [map_refl]
  exact h.same.grade _ (sub.trans (p.T.cell_sub hi))

theorem Inside.carrier (h : p.Inside U M e) : p.pts = U.carrier (p.I.map e) := by
  simpa only [map_refl] using h.maps.carrier (Subset.refl _)

theorem Inside.preserves (h : p.Inside U M e) :
    FaceTransport.Preserves p.T U p.history M p.I e (Function.Embedding.refl X) := by
  refine ⟨h.maps,?_,?_,h.rounds.rounds⟩
  · intro j hj A sub
    rw [map_refl]
    exact h.same.part _ (sub.trans (p.T.cell_sub hj))
  intro j hj A sub x hx
  rw [map_refl]
  exact h.same.row _ (sub.trans (p.T.cell_sub hj)) x hx

theorem Inside.legal (h : p.Inside U M e) (closed : InterClosed U.data.part)
    {u : ℕ} (hu : u ∈ p.I) (z : J) :
    Legal U.data.part U.data.grade U.data.cuts (M.mask z ∩ U.cell (e u))
      (restrictTo (U.cell (e u)) (M.cut z)) := by
  obtain ⟨a,b⟩ := h.rounds.sub (p.T.cell_sub hu) z
  rw [← h.cell u hu,← a,← b]
  have common : Common p.T.data U.data p.pts := ⟨p.ready.closed,closed,p.whole,h.same⟩
  exact common.legal (inter_subset_right.trans (p.T.cell_sub hu)) (p.legal z u)

end Patch
end
end VCSimpler.FO.Unsigned.FaceBoundary
