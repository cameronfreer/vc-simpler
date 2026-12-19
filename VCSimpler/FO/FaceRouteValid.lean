module

public import VCSimpler.FO.FaceRouteData
public import VCSimpler.FO.FacePathLink

/-! # Transporting finite presentations along the seed embedding -/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels
open Finset Unsigned Auxiliary Auxiliary.Survival FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section

variable {G X M : Type} [DecidableEq G] [DecidableEq X] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} {L : Levels F e} [lang.Structure (Base G)]
  [lang.Structure M] [DecidableEq M]

variable (f : Base G ↪[lang] M)

omit [DecidableEq X]

/-- A presentation survives any embedding of the seed, independently of
the order and other relations on the target. -/
theorem carried_valid {s : Finset G} {n : ℕ} [NeZero n]
    (P : DisjointBlock.Presentation n (F.block s) (L.supportAt n ∘ F.pos s)) :
    DisjointBlock.Presentation n (F.block s) (carried f L n ∘ F.pos s) := by
  simpa only [Function.comp_def,carried,map_eq_image] using P.push (atVertex f n).injective

omit [DecidableEq M] in
theorem carried_card (L : Levels F e) (n : ℕ) [NeZero n] (x : X) :
    (carried f L n x).card = (L.supportAt n x).card :=
  card_map _

omit [DecidableEq M] in
theorem carried_width {n : ℕ} [NeZero n] {x : X} (hx : L.Visible n x) :
    (carried f L n x).card = width n :=
  (carried_card f L n x).trans (Edge.card (L := L) ⟨x,hx,rfl⟩)

variable (L) (n : ℕ) [NeZero n]

/-- The union of the vertices in any finite family is carried by the
same embedding, including when the family has repeated members. -/
theorem carried_biUnion {ι : Type} (A : Finset ι) (p : ι → X) :
    A.biUnion (carried f L n ∘ p) =
      (A.biUnion (L.supportAt n ∘ p)).map (atVertex f n) := by
  simp only [Function.comp_def,carried,map_eq_image,biUnion_image]

theorem carried_biUnion_card {ι : Type} (A : Finset ι) (p : ι → X) :
    (A.biUnion (carried f L n ∘ p)).card = (A.biUnion (L.supportAt n ∘ p)).card := by
  rw [carried_biUnion,card_map]

/-- The number of distinct supports is also independent of the embedding. -/
theorem carried_image_card (A : Finset X) :
    (A.image (carried f L n)).card = (A.image (L.supportAt n)).card := by
  rw [← card_image_of_injective _ (map_injective (atVertex f n)),image_image]
  rfl

theorem carried_image_card_of_visible (A : Finset X) (vis : ∀ x ∈ A, L.Visible n x) :
    (A.image (carried f L n)).card = A.card := by
  rw [carried_image_card]
  exact card_image_iff.mpr fun _ hx _ hy => L.injective (vis _ hx) (vis _ hy)

end
end VCSimpler.FO.FacePool.Levels
