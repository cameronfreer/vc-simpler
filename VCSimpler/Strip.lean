module

public import VCSimpler.Square
public import VCSimpler.Factor

/-! # Moving one point along a chain of squares -/

@[expose] public section

namespace VCSimpler.Chart

variable {a n : ℕ} {ξ : Ordinal.{0}} {A : Chart (Fin a) ξ}
  {C : Chart (Fin n) ξ} {D : Chart (Fin (a+1)) ξ} {f : Fin a ↪ Fin n}

theorem donor_comp {m} (b : Fin a ↪ Fin m) (t : Fin m ↪ Fin n) :
    (donorInclusion b 1).trans (donorInclusion t 1) = donorInclusion (b.trans t) 1 := by
  apply Function.Embedding.ext
  intro i
  induction i using Fin.addCases with
  | left => simp only [Function.Embedding.trans_apply, donor_left]
  | right => simp only [Function.Embedding.trans_apply, donor_right]

/-- Pass the left protection request back through the final run of minimal steps.
At all earlier squares leave that edge free, so the right edge can still be protected. -/
theorem strip (hc : A.Embeds C f) (hd : A.Embeds D (Fin.castAddEmb 1)) (on : Prop) :
    ∃ G, Square C D f (Fin.castAddEmb 1) (Fin.castAddEmb 1) (donorInclusion f 1) on G := by
  induction n using Nat.strong_induction_on generalizing on with
  | ind n ih =>
  have le : a ≤ n := by simpa using Fintype.card_le_of_injective _ f.injective
  rcases le.eq_or_lt with rfl | lt
  · let e := onto (donorInclusion f 1)
    let G := D.reindex e.symm
    have hr : D.Embeds G (donorInclusion f 1) := Embeds.inverse e.symm (D.reindex_embeds e.symm)
    have hi : C.Embeds A (onto f).symm.toEmbedding := Embeds.inverse (onto f) hc
    have eq : ((onto f).symm.toEmbedding.trans (Fin.castAddEmb 1)).trans (donorInclusion f 1) =
        Fin.castAddEmb 1 := by
      apply Function.Embedding.ext; intro i
      exact (donor_left ..).trans (congrArg (Fin.castAdd 1) ((onto f).apply_symm_apply i))
    have hl := (hi.comp hd).comp hr
    rw [eq] at hl
    have map : (Fin.castAddEmb 1).trans (donorInclusion f 1) = f.trans (Fin.castAddEmb 1) :=
      Function.Embedding.ext (donor_left f 1)
    have fixed : G.Fixed (Fin.castAddEmb 1) ↔ D.Fixed (Fin.castAddEmb 1) := by
      have h := hr.fixed_comp (e := Fin.castAddEmb 1)
      rw [map,hl.fixed_comp,and_iff_left (C.fixed_onto f),and_iff_right (G.fixed_onto _)] at h
      exact h
    refine ⟨G,hl,hr,fun β => ?_,fun h => fixed.mpr (h.resolve_right fun m => m.2.2.1 (C.fixed_onto f)),
      fun _ => G.fixed_onto _,fun _ => mt fixed.mp⟩
    exact le_antisymm ((D.reindex_embeds e.symm).atGrade_le β |>.trans (le_max_right ..))
      (max_le (hl.atGrade_le β) (hr.atGrade_le β))
  · cases n with
    | zero => omega
    | succ n =>
    obtain ⟨B,b,t,rfl,hb,ht⟩ := hc.factor lt
    obtain ⟨E,i⟩ := ih n (Nat.lt_succ_self _) hb (on ∧ C.Fixed t)
    obtain ⟨G,s⟩ := (indexedPlacement t 1 rfl rfl on).square ht i.left
    have hG : Square C E t (Fin.castAddEmb 1) (Fin.castAddEmb 1) (donorInclusion t 1) on G := s
    have he : E.topGrade = max B.topGrade D.topGrade := by simpa only [atGrade_self] using i.grade ξ
    have bc : B.topGrade ≤ C.topGrade := by simpa only [atGrade_self] using ht.atGrade_le ξ
    rw [← donor_comp]
    refine ⟨G,hG.left,i.right.comp hG.right,?_,?_,?_,?_⟩
    · intro β
      rw [hG.grade,i.grade,← max_assoc,max_eq_left (ht.atGrade_le β)]
    · intro cond
      apply hG.left_min
      rcases cond with m | ⟨on,full,nm,flat⟩
      · exact .inl (i.left_min (.inl m))
      by_cases m : C.Fixed t
      · exact .inl (i.left_min (.inr ⟨⟨on,m⟩,full.trans_eq (ht.fixed_grade m).symm,
          fun k => nm (ht.fixed_comp.mpr ⟨m,k⟩),(ht.fixed_flat m).mpr flat⟩))
      · exact .inr ⟨on,he.trans_le (max_le bc full),m,flat⟩
    · intro cond
      apply hG.right.fixed_comp.mpr
      rcases cond with m | ⟨full,nm,flat⟩
      · obtain ⟨v,w⟩ := ht.fixed_comp.mp m
        exact ⟨hG.right_min (.inl v),i.right_min (.inl w)⟩
      have r := i.right_min (.inr ⟨bc.trans full,nm,flat⟩)
      refine ⟨hG.right_min ?_,r⟩
      by_cases m : C.Fixed t
      · exact .inl m
      · exact .inr ⟨full.trans_eq (i.right.fixed_grade r),i.free (fun h => m h.2) nm,
          (i.right.fixed_flat r).mp flat⟩
    · exact fun off nm => hG.free off (i.free (fun h => off h.1) nm)

end VCSimpler.Chart
