module

public import VCSimpler.FO.FacePoolPresentation
public import VCSimpler.FO.FaceTransversal

/-! # Replacing a prefix position by its chosen generator

An ordinary position is shared by all choices of representatives. At
a distinguished position use the actual generator instead. Projection
back to positions is a left inverse on each choice.
-/

@[expose] public section

namespace VCSimpler.FO.FacePool

open Finset UnsignedCode Auxiliary.DisjointBlock
open scoped Classical
noncomputable section

variable {I X V : Type} (tag : I ↪ V) (code : X → I)

namespace Clone

def project : V ⊕ X → V := Sum.elim id (tag ∘ code)

def place (pick : I → X) (v : V) : V ⊕ X :=
  if h : ∃ i, tag i = v then .inr (pick h.choose) else .inl v

variable {tag code} {pick : I → X}

theorem ordinary {v : V} (h : v ∉ Set.range tag) : place tag pick v = .inl v :=
  dite_eq_right h

@[simp] theorem tagged (tag : I ↪ V) (pick : I → X) (i : I) :
    place tag pick (tag i) = Sum.inr (pick i) := by
  have ex : ∃ j, tag j = tag i := ⟨_,rfl⟩
  rw [place,dite_eq_left ex,tag.injective ex.choose_spec]

theorem left (tag : I ↪ V) (rep : Function.RightInverse pick code) :
    Function.LeftInverse (project tag code) (place tag pick) := by
  intro v
  by_cases h : v ∈ Set.range tag
  · obtain ⟨i,rfl⟩ := h
    rw [tagged]
    exact congrArg tag (rep i)
  rw [ordinary h]
  rfl

variable [DecidableEq V] [DecidableEq X]

theorem generator (tag : I ↪ V) (rep : Function.RightInverse pick code)
    (x : X) (E : Finset V) :
    Sum.inr x ∈ E.image (place tag pick) ↔ tag (code x) ∈ E ∧ pick (code x) = x := by
  constructor
  · intro h
    obtain ⟨v,hv,hx⟩ := mem_image.mp h
    have eq : tag (code x) = v := congrArg (project tag code) hx.symm |>.trans (left tag rep v)
    rw [← eq,tagged] at hx
    exact ⟨eq.symm ▸ hv,Sum.inr.inj hx⟩
  · rintro ⟨h,hx⟩
    exact mem_image.mpr ⟨_,h,by rw [tagged,hx]⟩

/-- A change of representatives away from the support of an edge leaves
the entire edge unchanged. -/
theorem same {q : I → X} {E : Finset V}
    (agree : ∀ i, tag i ∈ E → pick i = q i) :
    E.image (place tag pick) = E.image (place tag q) := by
  apply image_congr
  intro v hv
  by_cases h : v ∈ Set.range tag
  · obtain ⟨i,rfl⟩ := h
    rw [tagged,tagged,agree i hv]
  rw [ordinary h,ordinary h]

end Clone

namespace View

variable [DecidableEq X] {C : Type} [Fintype I] [DecidableEq I] [Fintype C] {S : Scheme I C}
  {n k : ℕ} {parts : Finset (Finset (Fin k))}
  (T : View S univ parts) (hn : S.plan.threshold ≤ n) (pick : I → X)

/-- The vertices of a realized edge. -/
def cloned (a : Fin k) :=
  (T.edges hn a).image (Clone.place (⟨S.tag hn,S.tag_injective hn⟩ : I ↪ _) pick)

theorem cloned_presentation {p : Data (Fin k)} (hp : Admissible p)
    (mem : ∀ B, B ∈ parts ↔ p.part B) (rep : Function.RightInverse pick code) :
    Presentation n p (T.cloned hn pick) :=
  (T.presentation hn hp mem).push (Clone.left ⟨S.tag hn,S.tag_injective hn⟩ rep).injective

theorem cloned_tags (rep : Function.RightInverse pick code) (x : X) (a : Fin k) :
    Sum.inr x ∈ T.cloned hn pick a ↔ code x ∈ S.supp (T.code {a}) ∧ pick (code x) = x := by
  unfold cloned
  exact (Clone.generator (⟨S.tag hn,S.tag_injective hn⟩ : I ↪ _) rep x (T.edges hn a)).trans
    (and_congr_left' (T.tag_mem hn _ _))

theorem cloned_eq {l : ℕ} {Q : Finset (Finset (Fin l))} (U : View S univ Q)
    (q : I → X) {a : Fin k} {b : Fin l} (eq : T.code {a} = U.code {b})
    (agree : ∀ i ∈ S.supp (T.code {a}), pick i = q i) :
    T.cloned hn pick a = U.cloned hn q b := by
  unfold cloned
  rw [← T.coherent hn U eq]
  apply Clone.same (tag := (⟨S.tag hn,S.tag_injective hn⟩ : I ↪ _)) (E := T.edges hn a)
  exact fun i hi => agree i ((T.tag_mem hn i a).mp hi)

end View
end
end VCSimpler.FO.FacePool
