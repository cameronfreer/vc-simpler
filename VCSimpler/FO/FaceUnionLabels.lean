module

public import VCSimpler.FO.FaceBoundaryCover
public import VCSimpler.FO.FaceTransportRoots

/-! # Pasting departure labels on a finite union of faces -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceBoundary
open Finset UnsignedCode System.LinearLabels SupportGrade SupportRow Union.Rounds
open scoped Classical
noncomputable section

variable {X J : Type} [DecidableEq X] [LinearOrder J] {n m : ℕ}

/-- All rounds agree on the overlap, including unoccupied rounds. -/
def Coincide (L M : Records X J) (C : Finset X) : Prop :=
  ∀ z, L.mask z ∩ C = M.mask z ∩ C ∧ restrictTo C (L.cut z) = restrictTo C (M.cut z)

variable {C B : Finset X} {L M : Records X J}

omit [LinearOrder J] in
theorem Coincide.sub (h : Coincide L M C) (b : B ⊆ C) : Coincide L M B := by
  intro z
  obtain ⟨w,c⟩ := h z
  exact ⟨by rw [← inter_small (B := L.mask z) b,w,inter_small b],
    by rw [restrict_of_eq c b,restrict_twice b]⟩

omit [LinearOrder J] in
theorem Coincide.rounds (h : Coincide L M C) :
    FaceTransport.Rounds L M C (Function.Embedding.refl X) := by
  have eq (z) : FaceTransport.push (Function.Embedding.refl X) (restrictTo C (L.cut z)) =
      restrictTo C (M.cut z) := by
    rw [← (h z).2]
    funext t
    exact map_refl
  constructor
  · intro z _
    exact ⟨z,by rw [map_refl,map_refl,(h z).1],by rw [map_refl,eq]⟩
  · intro z _
    exact ⟨z,by rw [map_refl,map_refl,(h z).1],by rw [map_refl,eq]⟩

theorem mask_at (a : X → Mark J) (f : Fin n ↪ X) (z : J) :
    (labels (a ∘ f) f).mask z = (univ.map f).filter (fun x => present z (a x)) := by
  rw [filter_map]
  rfl

theorem cut_at (a : X → Mark J) (f : Fin n ↪ X) (z : J) (t : ℕ) :
    (labels (a ∘ f) f).cut z t =
    ((labels (a ∘ f) f).mask z).filter (fun x => (t : ℕ∞) ≤ time z (a x)) := by
  change (seq (a ∘ f) z t).map f = ((mask (a ∘ f) z).map f).filter _
  rw [filter_map]
  rfl

theorem labels_coincide {a b : X → Mark J} {f : Fin n ↪ X} {g : Fin m ↪ X}
    (hf : C ⊆ univ.map f) (hg : C ⊆ univ.map g) (eq : ∀ x ∈ C, a x = b x) :
    Coincide (labels (a ∘ f) f) (labels (b ∘ g) g) C := by
  intro z
  constructor
  · ext x
    rw [mask_at,mask_at,mem_inter,mem_inter,mem_filter,mem_filter]
    by_cases h : x ∈ C
    · simp only [eq _ h,hf h,hg h]
    · simp [h]
  · funext t
    ext x
    simp only [restrictTo,cut_at,mask_at,mem_inter,mem_filter]
    by_cases h : x ∈ C
    · simp only [eq _ h,hf h,hg h]
    · simp [h]

variable {ι : Type}

omit [LinearOrder J] [DecidableEq X] in
/-- A compatible family of labels determines labels on the union.
Values outside the union have no effect. -/
theorem paste_marks (S : Finset ι) (p : ι → Finset X) (a : ι → X → Mark J)
    (same : ∀ i ∈ S, ∀ j ∈ S, ∀ x ∈ p i, x ∈ p j → a i x = a j x) :
    ∃ b : X → Mark J, ∀ i ∈ S, ∀ x ∈ p i, a i x = b x := by
  refine ⟨fun x => if h : ∃ i ∈ S, x ∈ p i then a h.choose x else none,?_⟩
  intro i hi x hx
  have h : ∃ i ∈ S, x ∈ p i := ⟨i,hi,hx⟩
  simp only [dite_eq_left h]
  exact same i hi h.choose h.choose_spec.1 x hx h.choose_spec.2

end
end VCSimpler.FO.Unsigned.FaceBoundary
