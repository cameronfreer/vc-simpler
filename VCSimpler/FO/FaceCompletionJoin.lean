module

public import VCSimpler.FO.FaceCompletionStep

/-! # Inserting one admissible piece and discarding the former whole
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceCompletion
open Finset UnsignedCode System.LinearLabels Union.Rounds Completion
open scoped Classical
noncomputable section

variable {J : Type} [LinearOrder J] {a c d n : ℕ} {A : Data (Fin a)} {D : Data (Fin d)}
  {P Q R : Stage J}


variable {p : Data (Fin n)} {z : Fin n → Mark J}
  {f : Embedding P.p p} {g : Embedding D p}

theorem Join.not_sub (u : Join P D p z f g) : ¬ f.range ⊆ g.range := by
  intro sub
  have full := u.cover
  rw [union_eq_right.mpr sub] at full
  have e := g.card_range
  rw [full,card_univ,Fintype.card_fin] at e
  exact u.small.ne e.symm

theorem Join.maximal (u : Join P D p z f g) (B) (a : p.part B) (sub : f.range ⊆ B) :
    B = f.range ∨ B = univ := by
  by_cases eq : B = univ
  · exact .inr eq
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,eq⟩)
  rw [card_univ,Fintype.card_fin] at lt
  exact .inl (Subset.antisymm ((u.sides B a lt).resolve_right
    (fun t => u.not_sub (sub.trans t))) sub)

theorem Join.close (u : Join P D p z f g) (hd : Admissible D) :
    ∃ Q, ∃ k : Keep P Q, ∃ s : Step k, ∃ v : Embedding D Q.p,
      v.range = s.cell ∧ Q.n = n ∧ ∀ x y, g x = f y → v x = k.f y := by
  have h := drop_laws u.laws (C := f.range) (by rw [f.card_range]; exact u.large)
    (by rw [f.card_range]; exact u.grows) u.maximal
  have lab : Labelled (drop p f.range) z :=
    fun i C hc => (u.lab i C hc.1).forget fun _ a => a.1
  have proper : ∀ m, m < n → ∀ q : Data (Fin m), Embedding q (drop p f.range) → Admissible q := by
    intro m lt q i
    have card := i.card_range
    have ne : ¬ f.range ⊆ i.range := by
      intro sub
      rcases u.maximal i.range i.image_part.1 sub with e | e
      · exact i.image_part.2 e
      rw [e,card_univ,Fintype.card_fin] at card
      exact lt.ne card.symm
    let r := fromDrop i ne
    rcases u.sides r.range r.image_part (by simpa using lt) with sub | sub
    · obtain ⟨j,_⟩ := factorSide r f sub
      have small := card_lt_card (show r.range ⊂ f.range from ⟨sub,ne⟩)
      rw [r.card_range,f.card_range] at small
      exact P.proper _ small _ j
    · obtain ⟨j,_⟩ := factorSide r g sub
      exact hd.of_embedding j
  let Q : Stage J := ⟨n,drop p f.range,z,h,lab,proper⟩
  have tr : (last P.l).map f.toEmbedding = last z ∩ f.range := by
    rw [← (show z ∘ f.toEmbedding = P.l from funext u.old),Union.last_map]; rfl
  have rows (x) (hx : x ∈ last P.l) : p.row (last z) (f x) = P.p.row (last P.l) x := by
    have mem : f x ∈ last z ∩ f.range := by rw [← tr]; exact mem_map_of_mem _ hx
    have tie : p.grade (last z ∩ f.range) = p.grade (last z) := by rw [← tr,f.grade,u.final]
    rw [u.laws.agree _ f.range f.image_part tie _ mem,← tr,f.row]
  let k : Keep P Q := ⟨f.toEmbedding,u.old,fun B lt => ⟨fun b => ⟨(f.part B).mp b,fun e =>
    lt.ne (by simpa using congrArg Finset.card e)⟩,fun b => (f.part B).mpr b.1⟩,
    f.grade,f.row,u.final,rows⟩
  let v := intoDrop g u.not_sub
  refine ⟨Q,k,⟨g.range,v.image_part,by rw [g.card_range]; exact u.small,
    u.grows,u.cover,u.root,?_,u.inactive,u.grades,u.whole,u.rounds⟩,v,rfl,rfl,fun _ _ e => e⟩
  intro E a lt
  rcases u.sides E a.1 lt with sub | sub
  · have small := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,a.2⟩)
    rw [f.card_range] at small
    obtain ⟨U,_,rfl⟩ := subset_map_iff.mp sub
    exact .inl ⟨U,(f.part U).mpr a.1,by simpa using small,rfl⟩
  exact .inr sub

end
end VCSimpler.FO.Unsigned.FaceCompletion
