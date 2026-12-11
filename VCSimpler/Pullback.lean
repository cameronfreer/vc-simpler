module

public import VCSimpler.Block

/-! # Pulling a chart back along a closed embedding -/

@[expose] public section

namespace VCSimpler.Tables

variable {α β : Type} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]
    (p : Tables α) (e : β ↪ α) (hc : p.closed (Finset.univ.map e))

omit [Fintype α] [Fintype β] [DecidableEq β] in
theorem exists_map_of_subset {B : Finset β} {W : Finset α} (hw : W ⊆ B.map e) :
    ∃ R : Finset β, R.map e = W := by
  refine ⟨B.filter fun x => e x ∈ W, ?_⟩
  ext y
  constructor
  · rintro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact (Finset.mem_filter.mp hx).2
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (hw hy)
    exact Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨hx, hy⟩)

omit [Fintype α] [Fintype β] [DecidableEq β] in
theorem splits_map {U : Finset β} {P : Finset β → Prop} {Q : Finset α → Prop}
    (compat : ∀ V, V ⊆ U → (P V ↔ Q (V.map e))) :
    Splits P U ↔ Splits Q (U.map e) := by
  constructor
  · rintro ⟨C,D,c,d,hc,hd,ne,lc,ld,cover⟩
    refine ⟨C.map e,D.map e,Finset.map_subset_map.mpr c,Finset.map_subset_map.mpr d,
      (compat C c).mp hc,(compat D d).mp hd,fun h => ne (Finset.map_injective e h),
      by simpa using lc,by simpa using ld,?_⟩
    intro V hv sub
    obtain ⟨W,rfl⟩ := exists_map_of_subset e sub.1
    have s := Finset.map_subset_map.mp sub.1
    simpa only [Finset.map_subset_map] using
      cover W ((compat W s).mpr hv) ⟨s,fun h => sub.2 (Finset.map_subset_map.mpr h)⟩
  · rintro ⟨C,D,c,d,hc,hd,ne,lc,ld,cover⟩
    obtain ⟨L,rfl⟩ := exists_map_of_subset e c
    obtain ⟨R,rfl⟩ := exists_map_of_subset e d
    have l := Finset.map_subset_map.mp c
    have r := Finset.map_subset_map.mp d
    refine ⟨L,R,l,r,(compat L l).mpr hc,(compat R r).mpr hd,fun h => ne (h ▸ rfl),
      by simpa using lc,by simpa using ld,?_⟩
    intro V hv sub
    simpa only [Finset.map_subset_map] using cover (V.map e) ((compat V sub.1).mp hv)
      ⟨Finset.map_subset_map.mpr sub.1,fun h => sub.2 (Finset.map_subset_map.mp h)⟩

def pullback : Tables β where
  closed B := p.closed (B.map e)
  empty_closed := by simpa using p.empty_closed
  univ_closed := hc
  singleton_closed x := by simpa using p.singleton_closed (e x)
  inter_closed := by
    intro B V hB hV
    simpa only [Finset.map_inter] using p.inter_closed hB hV
  binary {U} hu size := (splits_map e (fun _ _ => Iff.rfl)).mpr
    (p.binary hu (by simpa using size))
  order := by
    let _ := p.order
    exact PartialOrder.lift (Finset.map e) (Finset.map_injective e)
  row B x := p.row (B.map e) (e x)
  row_pos hx := p.row_pos (Finset.mem_map_of_mem _ hx)
  row_outside hx := p.row_outside (by simpa using hx)

@[simp] theorem pull_grade (B : Finset β) : (p.pullback e hc).grade B = p.grade (B.map e) := by
  simp [grade, pullback, Finset.sup_map, Function.comp_def]

theorem minimal_pullback_iff (h : p.Legal) (B V : Finset β) :
    (p.pullback e hc).MinimalOver B V ↔ p.MinimalOver (B.map e) (V.map e) := by
  constructor
  · intro hm W hw ht
    obtain ⟨R, rfl⟩ := exists_map_of_subset e (subset_of_thin h hw)
    rw [← Finset.map_inter, ← Finset.map_inter] at ht
    exact congrArg (Finset.map e) (hm R hw ((Finset.map_injective e) ht))
  · intro hm R hr ht
    apply Finset.map_injective e
    exact hm _ hr (by simpa only [Finset.map_inter] using congrArg (Finset.map e) ht)

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem map_threshold (B : Finset β) (r : α → ℕ∞) (t : ℕ∞) :
    (threshold B (r ∘ e) t).map e = threshold (B.map e) r t := by
  ext y
  simp only [Finset.mem_map, mem_threshold, Function.comp_apply]
  constructor
  · rintro ⟨x, ⟨hx, ht⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, ht⟩
  · rintro ⟨⟨x, hx, rfl⟩, ht⟩
    exact ⟨x, ⟨hx, ht⟩, rfl⟩

theorem lawful_pullback {B : Finset β} {r : α → ℕ∞} (hr : p.Lawful (B.map e) r) :
    (p.pullback e hc).Lawful B (r ∘ e) := by
  constructor
  · rw [pull_grade]
    rcases hr.cap with hl | hu
    · exact Or.inl fun x hx => hl _ (Finset.mem_map_of_mem _ hx)
    · exact Or.inr fun x hx => by
        change min (r (e x)) _ = ((p.pullback e hc).grade B : ℕ∞)
        rw [pull_grade]
        exact hu _ (Finset.mem_map_of_mem e hx)
  · change p.Thin ((threshold B (r ∘ e) _).map e) _
    rw [pull_grade, map_threshold]
    exact hr.start
  · intro n hn
    change p.Thin ((threshold B (r ∘ e) _).map e) ((threshold B (r ∘ e) _).map e)
    rw [map_threshold, map_threshold]
    exact hr.step n (by simpa using hn)

theorem legal_pullback (h : p.Legal) : (p.pullback e hc).Legal := by
  constructor
  · intro V W B hv hw
    change p.Thin ((W ∩ V).map e) ((B ∩ V).map e)
    simpa only [Finset.map_inter] using h.trace hv hw
  · intro V R B hv hr
    change p.Thin (R.map e) ((B ∩ V).map e) at hr
    rw [Finset.map_inter] at hr
    obtain ⟨W, hw, ht⟩ := h.lift hv hr
    obtain ⟨S, rfl⟩ := exists_map_of_subset e (subset_of_thin h hw)
    exact ⟨S, hw, Finset.map_injective e (by simpa only [Finset.map_inter] using ht)⟩
  · intro V B hv
    apply lawful_pullback p e hc (r := fun x => (p.row (B.map e) x : ℕ∞))
    rw [Finset.map_inter]
    exact h.row_lawful hv
  · intro V B hv hm
    have ⟨hg, hl⟩ := h.minimal hv ((minimal_pullback_iff p e hc h B V).mp hm)
    refine ⟨by simpa only [pull_grade, Finset.map_inter] using hg, ?_⟩
    intro x hx
    change p.row (B.map e) (e x) = p.row ((B ∩ V).map e) (e x)
    rw [Finset.map_inter]
    exact hl _ (by simpa only [← Finset.map_inter, Finset.mem_map'] using hx)
  · intro V B hv hn hg x hx
    have hnm := fun hm => hn ((minimal_pullback_iff p e hc h B V).mpr hm)
    rw [pull_grade]
    exact h.nonminimal hv hnm (by simpa only [pull_grade, Finset.map_inter] using hg) (e x)
      (by simpa only [← Finset.map_inter, Finset.mem_map'] using hx)

end VCSimpler.Tables
