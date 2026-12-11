module

public import VCSimpler.Stage

/-! # Stabilization of finite charts in a tower -/

public section

namespace VCSimpler.Chart

variable {α : Type} [DecidableEq α] [Fintype α]

theorem ext_tables_label {ξ : Ordinal.{0}} {C D : Chart α ξ}
    (ht : C.tables = D.tables) (hl : C.label = D.label) : C = D := by
  cases C
  cases D
  cases ht
  cases hl
  rfl

omit [DecidableEq α] in
private theorem mem_top {l : α → Stamp} {x : α} : x ∈ finalTop l ↔ l x = none := by
  simp only [finalTop, Finset.mem_filter, Finset.mem_univ, true_and]

/-- If a projection has no additional top points it already displays all stamps. -/
theorem stable_of_card {η ξ : Ordinal.{0}} (C : Chart α ξ) (he : η ≤ ξ)
    (hc : (finalTop (C.project η he).label).card ≤ (finalTop C.label).card) :
    (C.project η he).label = C.label := by
  have hs : finalTop C.label ⊆ finalTop (C.project η he).label := by
    intro x hx
    rw [mem_top] at hx ⊢
    change Stamp.project η (C.label x) = none
    rw [hx]; rfl
  have ht := Finset.eq_of_subset_of_card_le hs hc
  funext x
  change Stamp.project η (C.label x) = C.label x
  rcases h : C.label x with _ | ⟨γ, n⟩
  · rfl
  by_cases hg : γ < η
  · simp [Stamp.project, hg]
  · have hnone : x ∈ finalTop (C.project η he).label := by
      rw [mem_top]; change Stamp.project η (C.label x) = none
      simp [h, Stamp.project, hg]
    have := mem_top.mp (ht.symm ▸ hnone)
    simp [h] at this

/-- A coherent tower of finite charts is constant in both tables and labels
on a tail. Minimizing the number of surviving points chooses such a tail. -/
theorem stabilizes {δ : Ordinal.{0}} (hd : 0 < δ)
    (C : (i : Set.Iio δ) → Chart α i.val)
    (proj : ∀ (i j : Set.Iio δ) (h : i ≤ j), (C j).project i h = C i) :
    ∃ i, ∀ j ≥ i, (C j).tables = (C i).tables ∧ (C j).label = (C i).label := by
  classical
  let f (j : Set.Iio δ) := (finalTop (C j).label).card
  have ex : ∃ n : ℕ, ∃ j, f j = n := ⟨_, ⟨0, hd⟩, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec ex
  refine ⟨i, fun j hij => ?_⟩
  have eq := proj i j hij
  have hcard : f i ≤ f j := hi ▸ Nat.find_min' ex ⟨j, rfl⟩
  have hs := stable_of_card (C j) hij (by simpa only [eq] using hcard)
  exact ⟨congrArg Chart.tables eq, (eq ▸ hs).symm⟩

theorem existsUnique_limit {δ : Ordinal.{0}} (hd : Order.IsSuccLimit δ)
    (C : (i : Set.Iio δ) → Chart α i.val)
    (proj : ∀ (i j : Set.Iio δ) (h : i ≤ j), (C j).project i h = C i) :
    ∃! D : Chart α δ, ∀ i : Set.Iio δ, D.project i i.property.le = C i := by
  have hpos : 0 < δ := bot_lt_iff_ne_bot.mpr hd.ne_bot
  obtain ⟨i, hst⟩ := stabilizes hpos C proj
  have hl (x : α) : Stamp.project δ ((C i).label x) = (C i).label x := by
    have h := (C i).visible x
    rcases he : (C i).label x with _ | ⟨β, n⟩
    · rfl
    by_cases hb : β < i.val
    · simp [Stamp.project, hb.trans i.property]
    · simp [he, Stamp.project, hb] at h
  let D : Chart α δ := {
    tables := (C i).tables, legal := (C i).legal, label := (C i).label, visible := hl
    blocks := fun β hβ => by
      let j : Set.Iio δ := ⟨max i.val (Order.succ β), max_lt i.property (hd.succ_lt hβ)⟩
      have hij : i ≤ j := (le_max_left i.val (Order.succ β) : i.val ≤ j.val)
      have hb : β < j.val := (Order.lt_succ β).trans_le (le_max_right _ _)
      obtain ⟨ht, hs⟩ := hst j hij
      simpa only [← ht, ← hs] using (C j).blocks β hb }
  have hp (j : Set.Iio δ) : D.project j j.property.le = C j := by
    rcases le_total i j with h | h
    · obtain ⟨ht, hs⟩ := hst j h
      apply ext_tables_label ht.symm
      funext x
      change Stamp.project j.val ((C i).label x) = (C j).label x
      rw [← hs]
      exact (C j).visible x
    · exact proj j i h
  refine ⟨D, hp, fun E hE => ?_⟩
  apply ext_tables_label
  · exact (congrArg Chart.tables (hE i)).trans (congrArg Chart.tables (hp i)).symm
  · funext x
    have eq (j : Set.Iio δ) : Stamp.project j.val (E.label x) = Stamp.project j.val (D.label x) :=
      congrArg (fun Z => Z.label x) ((hE j).trans (hp j).symm)
    have obs {s t : Stamp} (hs : Stamp.project δ s = s) (ht : Stamp.project δ t = t)
        (he : ∀ j : Set.Iio δ, Stamp.project j.val s = Stamp.project j.val t) : s = t := by
      have seen {a : Ordinal.{0}} {n : ℕ+} (ha : Stamp.project δ (some (a,n)) = some (a,n)) :
          a < δ := by simpa [Stamp.project] using ha
      cases s with
      | none =>
        cases t with
        | none => rfl
        | some t =>
          rcases t with ⟨a,n⟩
          simpa [Stamp.project, Order.lt_succ] using he ⟨Order.succ a, hd.succ_lt (seen ht)⟩
      | some s =>
        rcases s with ⟨a,n⟩
        have hx := he ⟨Order.succ a, hd.succ_lt (seen hs)⟩
        cases t with
        | none => simp [Stamp.project] at hx
        | some t =>
          rcases t with ⟨b,m⟩
          simp [Stamp.project] at hx
          simp [hx.2.1, hx.2.2]
    exact obs (E.visible x) (D.visible x) eq

end VCSimpler.Chart
