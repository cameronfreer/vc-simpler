module

public import VCSimpler.ProcessCount
public import VCSimpler.Descriptions

/-! # The total process count and counts at prescribed ranks -/

@[expose] public section

namespace VCSimpler.Scott

open TauCeti Reading Reading.Context UncountableModel Ordinal Cardinal

universe u

theorem Sample.same {ξ K L} (s : Sample.{u} ξ K) (t : Sample.{u} ξ L) :
    PotentialIso (L := chartLanguage) s.X.carrier t.X.carrier ↔ K = L := by
  constructor
  · intro p
    rw [← s.grade,← t.grade]
    exact le_antisymm ((levelLE_iff s.recv t.recv).mp (.of_potential p _))
      ((levelLE_iff t.recv s.recv).mp (.of_potential p.symm _))
  · rintro rfl
    exact potential_of_exact_empty s.recv.1 t.recv.1 s.generic t.generic

theorem Sample.distinct {ξ η K L} (s : Sample.{u} ξ K) (t : Sample.{u} η L)
    (lt : ξ < η) (small : K ≠ ⊤) :
    ¬ PotentialIso (L := chartLanguage) s.X.carrier t.X.carrier := by
  intro p
  have v := receiver_project t.recv (Order.succ_le_of_lt lt)
  have le := (levelLE_iff (receiver_project v (Order.le_succ ξ)) s.recv).mp
    (.of_potential p.symm _)
  rw [successor_unbounded v (fun _ => rfl),s.grade] at le
  exact small (top_unique le)

/-- Even restricting to the empty-top generics at uncountable stages gives
the full number of processes. -/
theorem count_including_generics (P : AllProcesses.{u} → Prop)
    (inc : ∀ w : Stage, first ≤ w.ξ → ∀ s : Sample w.ξ 0,
      P ⟦⟨s.X,trivial⟩⟧) : #(Subtype P) = ℵ_ 2 := by
  apply le_antisymm ((mk_subtype_le _).trans all_processes_le)
  let I := Set.Iio (ω_ (2 : Ordinal.{0}))
  let w (i : I) : Stage := ⟨first + i.val, (omega_pos 1).trans_le le_self_add,
    isPrincipal_add_omega 2 (omega_lt_omega.mpr one_lt_two) i.property⟩
  let s (i : I) := Classical.choice (samples.{u} (w i) 0)
  let q (i : I) : Subtype P := ⟨_,inc (w i) le_self_add (s i)⟩
  have mono : StrictMono (fun i => (w i).ξ) :=
    fun _ _ h => add_lt_add_of_le_of_lt le_rfl h
  have inj : Function.Injective q := by
    intro i j eq
    have p : PotentialIso (L := chartLanguage) (s i).X.carrier (s j).X.carrier :=
      Quotient.exact (congrArg Subtype.val eq)
    rcases lt_trichotomy i j with h|h|h
    · exact ((s i).distinct (s j) (mono h) ENat.zero_ne_top p).elim
    · exact h
    · exact ((s j).distinct (s i) (mono h) ENat.zero_ne_top p.symm).elim
  have h := Cardinal.lift_mk_le_lift_mk_of_injective inj
  unfold I at h
  rw [cardinalMk_Iio,card_omega] at h
  apply Cardinal.lift_le.{1,_}.mp
  simpa only [Cardinal.lift_aleph,Ordinal.lift_ofNat] using h

theorem all_processes_count : #AllProcesses.{u} = ℵ_ 2 := by
  apply le_antisymm all_processes_le
  exact (count_including_generics (fun _ : AllProcesses.{u} => True)
    (fun _ _ _ => trivial)).ge.trans (mk_subtype_le _)

def AtRank (ξ : Ordinal.{0}) (X : Model.{u}) := processRank X.carrier = Ordinal.lift.{u} ξ

/-- At a fixed rank only a countable interval of heights can contribute.
Take its least member; all the others are at most omega steps above it. -/
theorem countable_heights (δ : Ordinal.{0}) :
    {ξ : Ordinal.{0} | ξ ≤ δ ∧ δ ≤ ξ + ω}.Countable := by
  let S := {ξ : Ordinal.{0} | ξ ≤ δ ∧ δ ≤ ξ + ω}
  obtain ⟨μ,h,first⟩ := wellFounded_lt.has_min S ⟨δ,le_rfl,le_self_add⟩
  apply ((Set.countable_range fun i : ℕ => μ + (i : Ordinal)).insert (μ + ω)).mono
  intro ξ hx
  have lo : μ ≤ ξ := le_of_not_gt (first ξ hx)
  rcases (hx.1.trans h.2).eq_or_lt with e|lt
  · exact Or.inl e
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp (Ordinal.sub_lt_of_lt_add lt omega0_pos)
  exact Or.inr ⟨n, by simpa only [hn] using Ordinal.add_sub_cancel_of_le lo⟩

/-- This includes successor ranks and the first limit, without computing
the individual orbit ranks or identifying the precise last stage. -/
theorem countable_at_rank (δ : Ordinal.{0}) : Countable (Classes (AtRank.{u} δ)) := by
  let S := {ξ : Ordinal.{0} | ξ ≤ δ ∧ δ ≤ ξ + ω}
  have : Countable S := (countable_heights δ).to_subtype
  have spec (q : Classes (AtRank.{u} δ)) :
      ∃ p : S × Tag, Describes q.out.val.carrier p.1 p.2 := by
    obtain ⟨ξ,_,stop,t,l,r,a,h,e⟩ := description q.out.val.base
    have eq : processRank q.out.val.carrier = Ordinal.lift.{u} δ := q.out.property
    have lo := Ordinal.lift_le.mp ((reached_le_rank r).trans_eq eq)
    have hi := Ordinal.lift_le.mp (eq.ge.trans ((process_le _).mpr (terminal_stable r stop)))
    exact ⟨(⟨ξ,lo,hi⟩,t),l,r,a,h,e⟩
  choose code witness using spec
  have inj : Function.Injective code := by
    intro p q eq
    have k := witness p
    rw [eq] at k
    obtain ⟨_,r,_,ha,e⟩ := k
    obtain ⟨_,s,_,hb,f⟩ := witness q
    rw [← Quotient.out_eq p,← Quotient.out_eq q]
    exact Quotient.sound (potential_of_tag r s ha hb (e.trans f.symm))
  exact inj.countable

/-- Every nonzero limit below omega two has exactly countably many processes. -/
theorem cut_count (w : Stage) (lim : Order.IsSuccLimit w.ξ) :
    #(Classes (AtRank.{u} w.ξ)) = ℵ₀ := by
  let s (K : ℕ∞) := Classical.choice (samples.{u} w K)
  have r (K) : AtRank w.ξ (s K).X :=
    (rank_at_limit lim (s K).recv).mpr ((s K).grade.symm ▸ (s K).generic)
  let q (K) : Classes (AtRank.{u} w.ξ) := ⟦⟨(s K).X,r K⟩⟧
  have inj : Function.Injective q := fun i j eq => ((s i).same (s j)).mp (Quotient.exact eq)
  let := countable_at_rank.{u} w.ξ
  let := Infinite.of_injective (fun i : ℕ => q ↑i) (fun _ _ h => ENat.natCast_inj.mp (inj h))
  exact Cardinal.mk_eq_aleph0 _

end VCSimpler.Scott
