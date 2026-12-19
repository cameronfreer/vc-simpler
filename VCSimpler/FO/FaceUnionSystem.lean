module

public import VCSimpler.FO.FaceUnionSub
public import VCSimpler.FO.FaceBoundarySize

/-! # Induction conditions for the faces on a finite set of generators -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary
open Finset UnsignedCode System.LinearLabels SupportGrade SupportRow Union.Rounds
open scoped Classical
noncomputable section

variable {X J : Type} [DecidableEq X] [LinearOrder J] {n m : ℕ}
variable {G : Type} [DecidableEq G]
  {s t : Finset G} {p q : Patch (Finset G × ℕ) J}

def seed (z : G) : Finset G × ℕ := ({z},0)

/-- Every generator remains visible as a singleton piece. -/
structure Good (round : G → J) (s : Finset G) (p : Patch (Finset G × ℕ) J) : Prop where
  size : p.n = faceSize s.card
  points : ∀ x ∈ p.pts, x.1 ⊆ s
  codes : ∀ x ∈ p.tags, x.1 ⊆ s
  positive : ∀ x ∈ p.tags, x.1.Nonempty
  dep : ∀ x ∈ p.pts, p.mark x ≠ none
  seeds : ∀ z ∈ s, p.mark (seed z) = some (round z,1) ∧
    ∃ j ∈ p.I, p.T.pred j = ∅ ∧ p.T.cell j = {seed z}

/-- A face inclusion reflects both point and piece supports. -/
structure Below (t : Finset G) (p q : Patch (Finset G × ℕ) J) : Prop extends p.Sub q where
  points : ∀ x ∈ q.pts, x.1 ⊆ t → x ∈ p.pts
  codes : ∀ x ∈ q.tags, x.1 ⊆ t → x ∈ p.tags

/-- Intersecting any proper part with the old points gives a part of one smaller face. -/
def Older (s : Finset G) (p : Patch (Finset G × ℕ) J)
    (F : Finset G → Patch (Finset G × ℕ) J) : Prop :=
  1 < s.card → ∀ A, p.T.data.part A → A ⊂ p.pts →
    ∃ t ⊂ s, A.filter (fun x => x.1 ≠ s) ⊆ (F t).pts ∧
      (F t).T.data.part (A.filter (fun x => x.1 ≠ s))

theorem Good.seed_mem {round : G → J} (h : Good round s p) {z : G} (hz : z ∈ s) :
    seed z ∈ p.pts := by
  obtain ⟨j,hj,_,cell⟩ := (h.seeds _ hz).2
  exact p.T.cell_sub hj (by rw [cell]; exact mem_singleton_self _)

end
end VCSimpler.FO.Unsigned.FaceBoundary
