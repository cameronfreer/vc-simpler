module

public import VCSimpler.FO.FaceCompletionJoin

/-! # A fresh labelled pushout over an equal-grade root
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceCompletion
open Finset UnsignedCode System.LinearLabels Union.Rounds Completion
open scoped Classical
noncomputable section

variable {J : Type} [LinearOrder J] {a c d n : ℕ} {A : Data (Fin a)} {D : Data (Fin d)}
  {P Q R : Stage J}


open Pushout

theorem attach (large : 1 < P.n) (i : Embedding A P.p) (ai : a < P.n)
    (hd : Admissible D) (j : Embedding A D) (ad : a < d)
    (same : D.grade univ = A.grade univ) :
    ∃ Q, ∃ k : Keep P Q, ∃ s : Step k, ∃ v : Embedding D Q.p,
      v.range = s.cell ∧ Q.n + a = P.n + d ∧ ∀ x, v (j x) = k.f (i x) := by
  obtain ⟨w,hw,agree,final,gr,supp⟩ :=
    FaceCompletion.liftLabels hd.laws (P.lab.restrict i) j same
  obtain ⟨n,f,g,z,F,comm,over,hf,hg,raw,left,right⟩ :=
    common P.laws hd.laws P.lab hw i j agree
  obtain ⟨G,h,lab,_,_⟩ := ordinary raw (raw.both left right)
  let u := into (side P.p f P.laws.whole) h.left
  let v := into (side D g hd.laws.whole) h.right
  have old : z ∘ f = P.l := funext hf
  have new : z ∘ g = w := funext hg
  have rt : z ∘ (i.toEmbedding.trans f) = P.l ∘ i.toEmbedding := funext fun x => hf _
  have size := card_union_add_card_inter (univ.map f) (univ.map g)
  rw [h.cover,over] at size
  simp only [card_univ,card_map,Fintype.card_fin] at size
  have tie {B : Finset (Fin n)}
      (eq : G.grade (B ∩ univ.map g) = G.grade (B ∩ (univ.map f ∩ univ.map g))) :
      G.grade B = G.grade (B ∩ univ.map f) := by
    rw [← h.left.grade _ inter_subset_right]
    apply h.case_a
    rw [h.right.grade _ inter_subset_right,h.left.grade _ (inter_subset_right.trans inter_subset_left)]
    exact eq
  have sideMask (b) : G.grade (mask z b ∩ univ.map g) =
      G.grade (mask z b ∩ (univ.map f ∩ univ.map g)) := by
    rw [over,← mask_map,← mask_map,new,rt]
    exact (v.grade _).trans ((gr b).trans ((i.trans u).grade _).symm)
  have whole : G.grade univ = P.p.grade univ := by
    have eq : G.grade (univ ∩ univ.map g) =
        G.grade (univ ∩ (univ.map f ∩ univ.map g)) := by
      rw [univ_inter,univ_inter,over]
      exact (v.grade _).trans (same.trans ((i.trans u).grade _).symm)
    rw [tie eq,univ_inter]
    exact u.grade _
  have lastEq : G.grade (last z) = P.p.grade (last P.l) := by
    have eq : G.grade (last z ∩ univ.map g) =
        G.grade (last z ∩ (univ.map f ∩ univ.map g)) := by
      rw [over,← Union.last_map,← Union.last_map,new,rt]
      exact (v.grade _).trans (final.trans ((i.trans u).grade _).symm)
    rw [tie eq,← Union.last_map,old]
    exact u.grade _
  have join : Join P D G z u v := by
    refine ⟨h.laws,lab,hf,large,by omega,by omega,h.cover,
      ⟨i.range,i.image_part,by simpa using ai,?_⟩,?_,sideMask,?_,whole,lastEq,?_⟩
    · exact (map_map ..).trans over.symm
    · intro E he lt
      rcases (h.parts E).mp he with rfl | ⟨s,_⟩ | ⟨s,_⟩
      · simp at lt
      · exact .inl s
      · exact .inr s
    · intro b
      rw [tie (sideMask b),← mask_map,old]
      exact u.grade _
    · intro x b t e
      have mem : x ∈ univ.map f ∪ univ.map g := by rw [h.cover]; exact mem_univ _
      rcases mem_union.mp mem with l | r
      · obtain ⟨y,_,rfl⟩ := mem_map.mp l
        exact ⟨y,t,(hf _).symm.trans e⟩
      · obtain ⟨y,_,rfl⟩ := mem_map.mp r
        obtain ⟨x,b,hx⟩ := supp y _ _ ((hg _).symm.trans e)
        exact ⟨i x,b,hx⟩
  obtain ⟨Q,k,s,t,eq,sz,hit⟩ := join.close hd
  exact ⟨Q,k,s,t,eq,sz.symm ▸ size,fun x => hit _ _ (DFunLike.congr_fun comm.symm x)⟩

theorem exact_overlap {k : Keep P Q} (s : Step k) (v : Embedding D Q.p)
    (eq : v.range = s.cell) (size : Q.n + a = P.n + d) (i : Embedding A P.p) (j : Embedding A D)
    (hit : ∀ x, v (j x) = k.f (i x)) :
    univ.map k.f ∩ s.cell = i.range.map k.f := by
  have tr : (j.trans v).range ⊆ univ.map k.f ∩ s.cell := by
    rw [← eq]
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    change v (j y) ∈ _
    exact mem_inter.mpr ⟨by rw [hit]; exact mem_map_of_mem _ (mem_univ _),mem_map_of_mem _ (mem_univ _)⟩
  have e : (j.trans v).toEmbedding = i.toEmbedding.trans k.f := Function.Embedding.ext hit
  rw [Embedding.range,e,← map_map] at tr
  have sz := card_union_add_card_inter (univ.map k.f) s.cell
  have card : s.cell.card = d := eq ▸ v.card_range
  rw [s.cover,card,card_map,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin] at sz
  symm
  apply eq_of_subset_of_card_le tr
  rw [card_map,card_map,card_univ,Fintype.card_fin]
  omega

theorem request_bounded (large : 1 < P.n) (E : Finset (Fin P.n)) (lt : E.card < P.n)
    (i : Embedding A P.p) (sm : d < E.card) (hd : Admissible D)
    (j : Embedding A D) (same : D.grade univ = A.grade univ) :
    ∃ Q, ∃ k : Keep P Q, Built k ∧ k.Old E.card ∧ Q.n ≤ P.n + d ∧
      ∃ v : Embedding D Q.p, ∀ x, v (j x) = k.f (i x) := by
  have ai := j.le.trans_lt (sm.trans lt)
  rcases j.le.eq_or_lt with eq | ad
  · have onto : Function.Surjective j := by
      subst d
      exact Finite.injective_iff_surjective.mp j.toEmbedding.injective
    obtain ⟨inv,back⟩ := j.inverse onto (P.proper _ ai _ i).laws
    exact ⟨P,Keep.refl P,.refl _,fun B hb lb _ => ⟨B,hb,lb,by simp [Keep.refl]⟩,
      Nat.le_add_right _ _,inv.trans i,fun x => congrArg i.toEmbedding (back x)⟩
  obtain ⟨Q,k,s,v,eq,sz,hit⟩ := attach large i ai hd j ad same
  exact ⟨Q,k,Built.step (k := Keep.refl P) (.refl _) s,
    s.old (by rw [← eq,v.card_range]; exact sm),by omega,v,hit⟩

theorem request (large : 1 < P.n) (E : Finset (Fin P.n)) (lt : E.card < P.n)
    (i : Embedding A P.p) (sm : d < E.card) (hd : Admissible D)
    (j : Embedding A D) (same : D.grade univ = A.grade univ) :
    ∃ Q, ∃ k : Keep P Q, Built k ∧ k.Old E.card ∧
      ∃ v : Embedding D Q.p, ∀ x, v (j x) = k.f (i x) := by
  obtain ⟨Q,k,b,o,_,hit⟩ := request_bounded large E lt i sm hd j same
  exact ⟨Q,k,b,o,hit⟩

end
end VCSimpler.FO.Unsigned.FaceCompletion
