module

public import VCSimpler.ColoredStrip

/-! # Pasting ordinary colored strips over an arbitrary closed root -/

@[expose] public section

namespace VCSimpler.Chart

variable {a n m : ℕ} {ξ : Ordinal.{0}} {A : Chart (Fin a) ξ}
  {C : Chart (Fin n) ξ} {D : Chart (Fin m) ξ} {f : Fin a ↪ Fin n} {g : Fin a ↪ Fin m}

theorem colored_span (hc : A.Embeds C f) (hd : A.Embeds D g)
    {c : Fin n → ℕ} {d : Fin m → ℕ} (lc : C.tables.ColorLaw c) (rc : D.tables.ColorLaw d)
    (colors : ∀ i, c (f i) = d (g i)) :
    ∃ (k : ℕ) (G : Chart (Fin k) ξ) (u : Fin k → ℕ) (l : Fin n ↪ Fin k) (r : Fin m ↪ Fin k),
      C.Embeds G l ∧ D.Embeds G r ∧ f.trans l = g.trans r ∧ G.tables.ColorLaw u ∧ k + a = n + m ∧
      (∀ i, u (l i) = c i) ∧ (∀ j, u (r j) = d j) ∧
      (∀ x, (∃ i, l i = x) ∨ ∃ j, r j = x) ∧
      (∀ β, G.atGrade β = max (C.atGrade β) (D.atGrade β)) ∧
      (G.Fixed l ↔ D.Fixed g) ∧ (G.Fixed r ↔ C.Fixed f) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
  have le : a ≤ m := by simpa using Fintype.card_le_of_injective _ g.injective
  rcases le.eq_or_lt with rfl | lt
  · let b := (onto g).symm.toEmbedding
    have hr := (Embeds.inverse (onto g) hd).comp hc
    have hid : C.Embeds C (Function.Embedding.refl _) :=
      ⟨by simp,by simp,by simp,fun _ => rfl⟩
    refine ⟨_,C,c,_,_,hid,hr,?_,lc,rfl,fun _ => rfl,?_,fun x => .inl ⟨x,rfl⟩,?_,
      iff_of_true (C.fixed_onto _) (D.fixed_onto _),?_⟩
    · exact Function.Embedding.ext fun i => congrArg f ((onto g).symm_apply_apply i).symm
    · exact fun j => (colors (b j)).trans (congrArg d ((onto g).apply_symm_apply j))
    · exact fun β => (max_eq_left (hr.atGrade_le β)).symm
    · exact (hc.fixed_comp (e := b)).trans (and_iff_left (A.fixed_onto b))
  cases m with
  | zero => omega
  | succ m =>
  obtain ⟨B,b,t,rfl,hb,ht⟩ := hd.factor lt
  obtain ⟨k,E,u,l,r,hl,hr,eq,ec,sz,ul,ur,cov,grade,left,right⟩ :=
    ih m (Nat.lt_succ_self _) hb (ht.colors rc) colors
  obtain ⟨p,e,front⟩ := enumerate_node t
  have size : p = 1 := by
    have := Fintype.card_congr e
    simp at this
    omega
  subst p
  let F := D.reindex e
  have he : F.Embeds D e.toEmbedding := D.reindex_embeds e
  have hi := Embeds.inverse e he
  have back : t.trans e.symm.toEmbedding = Fin.castAddEmb 1 :=
    Function.Embedding.ext fun i => e.symm_apply_eq.mpr (front i).symm
  have hF := ht.comp hi
  rw [back] at hF
  let v : Fin (k+1) → ℕ := Fin.append u ((d ∘ e) ∘ Fin.natAdd m)
  have vl : v ∘ Fin.castAdd 1 = u := by ext; simp [v]
  have vr : v ∘ donorInclusion r 1 = d ∘ e := by
    funext i
    induction i using Fin.addCases with
    | left i =>
      rw [Function.comp_apply, donor_left, ← Function.comp_apply (f := v) (g := Fin.castAdd 1), vl,ur]
      simp [front]
    | right i => simp [donor_right,v]
  have le : E.tables.ColorLaw (v ∘ Fin.castAdd 1) := by rw [vl]; exact ec
  have re : F.tables.ColorLaw (v ∘ donorInclusion r 1) := by rw [vr]; exact he.colors rc
  obtain ⟨G,gl,gr,gc,gg,gx,gy⟩ := plain_strip hr hF v le re
  refine ⟨_,G,v,_,_,hl.comp gl,hi.comp gr,?_,gc,by omega,?_,?_,?_,?_,?_,?_⟩
  · change (f.trans l).trans (Fin.castAddEmb 1) =
      b.trans ((t.trans e.symm.toEmbedding).trans (donorInclusion r 1))
    rw [eq,back]
    exact Function.Embedding.ext fun i => (donor_left r 1 (b i)).symm
  · exact fun i => (congrFun vl (l i)).trans (ul i)
  · exact fun j => (congrFun vr (e.symm j)).trans (congrArg d (e.apply_symm_apply j))
  · intro x
    induction x using Fin.addCases with
    | left i =>
      rcases cov i with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · exact .inl ⟨j,rfl⟩
      · right
        refine ⟨e (Fin.castAdd 1 j),?_⟩
        exact (congrArg (donorInclusion r 1) (e.symm_apply_apply _)).trans (donor_left ..)
    | right i =>
      right
      refine ⟨e (Fin.natAdd m i),?_⟩
      exact (congrArg (donorInclusion r 1) (e.symm_apply_apply _)).trans (donor_right ..)
  · intro β
    rw [gg,grade]
    have same : F.atGrade β = D.atGrade β := le_antisymm (he.atGrade_le β) (hi.atGrade_le β)
    rw [same,max_assoc,max_eq_right (ht.atGrade_le β)]
  · have fixed := hi.fixed_comp (e := t)
    rw [back,and_iff_right (F.fixed_onto _)] at fixed
    rw [gl.fixed_comp,gx,fixed,left,ht.fixed_comp]
  · rw [gr.fixed_comp,gy,right,and_iff_left (F.fixed_onto _)]

end VCSimpler.Chart
