module

public import VCSimpler.TowerLift

/-! # Projecting receiving models -/

@[expose] public section

namespace VCSimpler

namespace BaseChart.Fits

variable {n m : ℕ} {a : BaseChart n} {d : BaseChart m} {f : Fin n → Fin m}

theorem grade (h : a.Fits d f) (B : Finset (Fin n)) : d.val.grade (B.image f) = a.val.grade B := by
  unfold Tables.grade
  rw [Finset.sup_image]
  exact Finset.sup_congr rfl (fun x hx => (h.2.2.2 B x hx).symm)

theorem lawful_image (h : a.Fits d f) {B : Finset (Fin n)} {v : Fin m → ℕ∞}
    (law : a.val.Lawful B (v ∘ f)) : d.val.Lawful (B.image f) v := by
  have eq (t : ℕ∞) : Tables.threshold (B.image f) v t = (Tables.threshold B (v ∘ f) t).image f := by
    ext y
    simp only [Tables.mem_threshold, Finset.mem_image,Function.comp_apply]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,le⟩; exact ⟨x,⟨hx,le⟩,rfl⟩
    · rintro ⟨x,⟨hx,le⟩,rfl⟩; exact ⟨⟨x,hx,rfl⟩,le⟩
  refine ⟨?_,?_,?_⟩
  · rcases law.cap with hl | hu
    · apply Or.inl
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      rw [h.grade,← h.2.2.2 B x hx]
      exact hl x hx
    · apply Or.inr
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      rw [h.grade]; exact hu x hx
  · rw [h.grade,eq]; exact (h.2.2.1 ..).mp law.start
  · intro t ht
    rw [h.grade] at ht
    rw [eq,eq]; exact (h.2.2.1 ..).mp (law.step t ht)

end BaseChart.Fits

namespace Reading

open Coding

variable {M : Type*} [chartLanguage.Structure M] {ξ η : Ordinal.{0}} {l : M → Stamp}

theorem receiver_project (r : Receiver ξ l) (hη : η ≤ ξ) :
    Receiver η (fun x => (l x).project η) := by
  classical
  refine ⟨lawful_project r.1 hη,?_⟩
  intro n a k D fits minimal xs names root
  let f := Fin.castAdd (n := n) k
  let V := Finset.univ.image f
  let s : Fin (n+k) → Stamp := Fin.append (l ∘ xs) (fun _ => none)
  have left (i : Fin n) : s (f i) = l (xs i) := by simp [s,f]
  have vis (x) : (s x).project ξ = s x := by
    induction x using Fin.addCases with
    | left i => exact left i ▸ r.1.visible (xs i)
    | right i => simp [s,Stamp.project]
  let target : RootLabel D.tables V ξ := {
    label := s, visible := vis, blocks := fun β hb => by
      have eq : startingMask s β ∩ V = (startingMask (l ∘ xs) β).image f := by
        ext x; simp only [Finset.mem_inter,mem_startingMask,V,Finset.mem_image,Finset.mem_univ,true_and]
        constructor
        · rintro ⟨hp,⟨i,rfl⟩⟩; exact ⟨i,by simpa only [Function.comp_apply, ← left] using hp,rfl⟩
        · rintro ⟨i,hp,rfl⟩; exact ⟨(left i).symm ▸ hp,⟨i,rfl⟩⟩
      rw [eq]
      apply fits.lawful_image
      have off : (fun x => (s x).offset β) ∘ f = (fun i => (l (xs i)).offset β) :=
        funext fun i => congrArg (Stamp.offset β) (left i)
      rw [off]; exact r.1.blocks a xs names β hb }
  obtain ⟨E,ht,hp,hr,hm⟩ := RootLabel.extend D ((fits.2.1 Finset.univ).mp a.val.univ_closed)
    minimal hη target (fun x hx => by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact (congrArg (Stamp.project η) (left i)).trans (root i))
  have base : E.base = D.base := Subtype.ext ht
  obtain ⟨ys,hn,he⟩ := r.2 n a k E (base ▸ fits) hm xs names (fun i =>
    (left i).symm.trans (hr (f i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).symm)
  exact ⟨ys,base ▸ hn,fun i => (congrArg (Stamp.project η) (he i)).trans (hp i)⟩

end Reading
end VCSimpler
