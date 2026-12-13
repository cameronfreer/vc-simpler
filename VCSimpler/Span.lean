module

public import VCSimpler.FitDonor
public import VCSimpler.RequestChain

/-! # Amalgamating arbitrary charts by iterating the one-point strip -/

@[expose] public section

namespace VCSimpler.Chart

variable {a n m : ℕ} {ξ : Ordinal.{0}} {A : Chart (Fin a) ξ}
  {C : Chart (Fin n) ξ} {D : Chart (Fin m) ξ} {f : Fin a ↪ Fin n} {g : Fin a ↪ Fin m}

/-- The first leg of an amalgam must be minimal whenever the opposite leg
over the root was minimal. The symmetric assertion holds in the same chart. -/
theorem span (hc : A.Embeds C f) (hd : A.Embeds D g) :
    ∃ (k : ℕ) (G : Chart (Fin k) ξ) (l : Fin n ↪ Fin k) (r : Fin m ↪ Fin k),
      C.Embeds G l ∧ D.Embeds G r ∧ f.trans l = g.trans r ∧
      (∀ β, G.atGrade β = max (C.atGrade β) (D.atGrade β)) ∧
      (D.Fixed g → G.Fixed l) ∧ (C.Fixed f → G.Fixed r) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
  have le : a ≤ m := by simpa using Fintype.card_le_of_injective _ g.injective
  rcases le.eq_or_lt with rfl | lt
  · let b := (onto g).symm.toEmbedding
    have hr := (Embeds.inverse (onto g) hd).comp hc
    have hid : C.Embeds C (Function.Embedding.refl _) :=
      ⟨by simp,by simp,by simp,fun _ => rfl⟩
    refine ⟨_,C,_,_,hid,hr,?_,fun β => (max_eq_left (hr.atGrade_le β)).symm,
      fun _ => C.fixed_onto _,fun h => hc.fixed_comp.mpr ⟨h,A.fixed_onto b⟩⟩
    exact Function.Embedding.ext fun i => congrArg f ((onto g).symm_apply_apply i).symm
  cases m with
  | zero => omega
  | succ m =>
  obtain ⟨B,b,t,rfl,hb,ht⟩ := hd.factor lt
  obtain ⟨k,E,l,r,hl,hr,eq,grade,left,right⟩ := ih m (Nat.lt_succ_self _) hb
  obtain ⟨d,e,front⟩ := enumerate_node t
  have size : d = 1 := by
    have := Fintype.card_congr e
    simp at this
    omega
  subst d
  let F := D.reindex e
  have he : F.Embeds D e.toEmbedding := D.reindex_embeds e
  have hi := Embeds.inverse e he
  have back : t.trans e.symm.toEmbedding = Fin.castAddEmb 1 :=
    Function.Embedding.ext fun i => e.symm_apply_eq.mpr (front i).symm
  have hF := ht.comp hi
  rw [back] at hF
  obtain ⟨G,s⟩ := strip hr hF False
  refine ⟨_,G,_,_,hl.comp s.left,hi.comp s.right,?_,?_,?_,?_⟩
  · change (f.trans l).trans (Fin.castAddEmb 1) = b.trans ((t.trans e.symm.toEmbedding).trans (donorInclusion r 1))
    rw [eq,back]
    exact Function.Embedding.ext fun i => (donor_left r 1 (b i)).symm
  · intro β
    rw [s.grade,grade]
    have small := ht.atGrade_le β
    have same : F.atGrade β = D.atGrade β := le_antisymm (he.atGrade_le β) (hi.atGrade_le β)
    rw [same,max_assoc,max_eq_right small]
  · intro h
    obtain ⟨mt,mb⟩ := ht.fixed_comp.mp h
    have mf : F.Fixed (Fin.castAddEmb 1) := by
      rw [← back]
      exact hi.fixed_comp.mpr ⟨F.fixed_onto _,mt⟩
    exact s.left.fixed_comp.mpr ⟨s.left_min (.inl mf),left mb⟩
  · intro h
    exact s.right.fixed_comp.mpr ⟨s.right_min (.inl (right h)),F.fixed_onto _⟩

end VCSimpler.Chart
