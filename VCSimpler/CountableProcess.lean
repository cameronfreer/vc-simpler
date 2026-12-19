module

public import VCSimpler.Census
public import VCSimpler.MaximalSpectrum
public import VCSimpler.RankInvariance
public import VCSimpler.Spectrum

/-! # Countable representatives of infinitary Scott processes -/

@[expose] public section

namespace VCSimpler.Scott

open Ordinal Reading TauCeti

/-- A Scott class has a presentation on the natural numbers exactly when
its process rank is countable. The terminal record can then be realized
at the same stage on ℕ. -/
theorem countable_representative_iff (M : Model.{0}) :
    processRank M.carrier < ω₁ ↔
      ∃ s : chartLanguage.Structure ℕ, InScottClass M s := by
  constructor
  · intro low
    obtain ⟨ξ,_,⟨_,r⟩,stop⟩ := M.base.last_any
    have small : ξ < ω₁ := by simpa using (reached_le_rank r).trans_lt low
    obtain ⟨_,h⟩ := terminal_record r stop
    obtain ⟨s,p,v,g⟩ := realize_record small (h.admissible r)
    refine ⟨s,?_,(potential_iff_record v r g h).mpr rfl⟩
    have base := receiver_project v (show 0 ≤ ξ from bot_le)
    have zero : (fun x => (p x).project 0) = fun _ => none := by
      funext x
      rcases p x with _ | ⟨β,d⟩ <;> simp [Stamp.project]
    exact receiver_zero_iff.mp (zero ▸ base)
  · rintro ⟨s,_,same⟩
    exact (ranks_of_potential same).1.symm.trans_lt
      (selfStabilizationOrdinal_lt_omega_one (L := chartLanguage) ℕ)

open Cardinal TauCeti.RelationalConfiguration

/-- Sending a model on ℕ to its Scott class identifies isomorphism types
on ℕ with all realized processes of countable rank. -/
noncomputable def countableProcessEquiv :
    BaseType ≃ Classes (fun M : Model.{0} => processRank M.carrier < ω₁) := by
  let P := fun M : Model.{0} => processRank M.carrier < ω₁
  let f (c : BaseModel) : Subtype P :=
    ⟨⟨ℕ,c.val.toStructure,mem_modelsOf.mp c.property⟩,by
      let := c.val.toStructure
      exact selfStabilizationOrdinal_lt_omega_one (L := chartLanguage) ℕ⟩
  have same (c d : BaseModel) :
      isoSetoidOn ℕ Coding.sentence c d ↔ potential P (f c) (f d) :=
    (isoSetoid_apply (c := c.val) (d := d.val)).trans
      (@countable_potentialIso_iff_iso chartLanguage ℕ ℕ c.val.toStructure d.val.toStructure
        inferInstance inferInstance).symm
  let F : BaseType → Classes P := Quotient.map f (fun c d h => (same c d).mp h)
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro a b
    induction a, b using Quotient.inductionOn₂ with
    | _ c d =>
      intro h
      exact Quotient.sound ((same c d).mpr (Quotient.exact h))
  · intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      obtain ⟨s,h⟩ := (countable_representative_iff x.val).mp x.property
      let c := RelationalConfiguration.ofStructure chartLanguage ℕ
      have eq : c.toStructure = s := toStructure_ofStructure s
      have hc : InScottClass x.val c.toStructure := by rw [eq]; exact h
      refine ⟨⟦(⟨c,mem_modelsOf.mpr hc.1⟩ : BaseModel)⟧,?_⟩
      exact Quotient.sound hc.2

/-- Exactly ℵ₁ realized infinitary Scott processes have countable process rank. -/
theorem countable_rank_processes_card :
    #(Classes (fun M : Model.{0} => processRank M.carrier < ω₁)) = ℵ₁ := by
  have size : #BaseType = ℵ₁ :=
    mk_quotient_isoSetoidOn_nat_eq_aleph_one_of_not_hasVaughtDichotomy
      (not_hasVaughtDichotomy_iff.mpr finite_profile_spectrum)
  simpa [size] using Cardinal.mk_congr_lift countableProcessEquiv.symm

end VCSimpler.Scott
