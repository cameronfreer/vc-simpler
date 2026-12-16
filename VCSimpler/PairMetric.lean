module

public import VCSimpler.ExtremeChain
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-! # The tree of closed pairs

In each named chart the closed pairs connect the chart, and a removable
point has at most one neighbor there. Finite covers then rule out cycles.
-/

@[expose] public section

namespace VCSimpler.Reading

open TauCeti Ordinal Coding Chart Context

/-- Join distinct points when they name a two-point chart in either order. -/
noncomputable def pairGraph (M : Type*) [chartLanguage.Structure M] : SimpleGraph M where
  Adj x y := x ≠ y ∧ ((∃ A : BaseChart 2, Names A ![x,y]) ∨ ∃ A : BaseChart 2, Names A ![y,x])
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}
  {m : ℕ} {C : BaseChart m} {xs : Fin m → M}

private theorem named_pair_iff (law : Lawful ξ l) (hx : Names C xs) {i j : Fin m} (ne : i ≠ j) :
    (∃ A : BaseChart 2, Names A ![xs i, xs j]) ↔ C.val.closed {i,j} := by
  let e : Fin 2 ↪ Fin m := ⟨![i,j], by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [ne, ne.symm]⟩
  have pair : Finset.univ.map e = {i,j} := by
    rw [Finset.univ_fin2, Finset.map_insert, Finset.map_singleton]
    rfl
  have tuple : xs ∘ e = ![xs i, xs j] := by funext k; fin_cases k <;> rfl
  rw [← tuple, ← pair]
  let D := law.namedChart C xs hx
  have diag := diagram_of_names law hx
  constructor
  · rintro ⟨A, ha⟩
    have fit := fits_of_names diag A e ha
    rw [Finset.map_eq_image]
    exact (fit.2.1 _).mp A.val.univ_closed
  · intro closed
    exact ⟨(D.restrict e closed).base, (diag.2 _ _ _).mpr (D.restrict_embeds e closed).fits⟩

/-- Adjacency within a named chart is exactly closedness of a distinct pair. -/
theorem pair_adj_iff (law : Lawful ξ l) (hx : Names C xs) (i j : Fin m) :
    (pairGraph M).Adj (xs i) (xs j) ↔ i ≠ j ∧ C.val.closed {i,j} := by
  constructor
  · rintro ⟨neq, h⟩
    have ne : i ≠ j := fun e => neq (congrArg xs e)
    refine ⟨ne, ?_⟩
    rcases h with h | h
    · exact (named_pair_iff law hx ne).mp h
    · rw [Finset.pair_comm]
      exact (named_pair_iff law hx ne.symm).mp h
  · rintro ⟨ne, closed⟩
    exact ⟨(diagram_of_names law hx).1.ne ne, .inl ((named_pair_iff law hx ne).mpr closed)⟩

/-- The graph on the chart indices already connects any two of its points. -/
private theorem chart_reachable (law : Lawful ξ l) (hx : Names C xs) (i j : Fin m) :
    ((pairGraph M).comap xs).Reachable i j := by
  let G := (pairGraph M).comap xs
  suffices go : ∀ U, C.val.closed U → ∀ a ∈ U, ∀ b ∈ U, G.Reachable a b from
    go _ C.val.univ_closed i (Finset.mem_univ _) j (Finset.mem_univ _)
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hu a ha b hb
    by_cases ne : a = b
    · subst b
      exact .refl _
    by_cases small : U.card ≤ 2
    · have eq : {a,b} = U := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
        (small.trans_eq (Finset.card_pair ne).symm)
      have edge : G.Adj a b := (pair_adj_iff law hx a b).mpr ⟨ne, eq.symm ▸ hu⟩
      exact edge.reachable
    -- For three or more points the two parts intersect, so we can join paths there.
    obtain ⟨A, B, au, bu, ca, cb, _, na, nb, cover⟩ : Splits C.val.closed U :=
      C.val.binary hu (by omega)
    have overlap : 0 < (A ∩ B).card := by
      have sum := Finset.card_union_add_card_inter A B
      have bound := Finset.card_le_card (Finset.union_subset au bu)
      omega
    obtain ⟨k, hk⟩ := Finset.card_pos.mp overlap
    obtain ⟨ka, kb⟩ := Finset.mem_inter.mp hk
    have toK (x) (h : x ∈ U) : G.Reachable x k := by
      have proper : {x} ⊂ U := by
        refine ⟨Finset.singleton_subset_iff.mpr h, fun sub => ?_⟩
        have := Finset.card_le_card sub
        rw [Finset.card_singleton] at this
        omega
      rcases cover _ (C.val.singleton_closed x) proper with hA | hB
      · exact ih A (Finset.ssubset_iff_subset_ne.mpr ⟨au, fun e => by subst A; omega⟩) ca
          x (Finset.singleton_subset_iff.mp hA) k ka
      · exact ih B (Finset.ssubset_iff_subset_ne.mpr ⟨bu, fun e => by subst B; omega⟩) cb
          x (Finset.singleton_subset_iff.mp hB) k kb
    exact (toK a ha).trans (toK b hb).symm

/-- Distances between points named together are bounded by the chart size. -/
theorem pair_dist (law : Lawful ξ l) {m : ℕ} {C : BaseChart m} {xs : Fin m → M}
    (hx : Names C xs) (i j : Fin m) :
    (pairGraph M).dist (xs i) (xs j) ≤ m := by
  have hr := chart_reachable law hx i j
  obtain ⟨p, hp, len⟩ := hr.exists_path_of_dist
  apply ((SimpleGraph.Hom.comap xs (pairGraph M)).dist_le hr).trans
  exact len.ge.trans (hp.length_lt_natCard.le.trans_eq (Nat.card_fin m))

private theorem removable (C : BaseChart m) (size : 1 < (Finset.univ : Finset (Fin m)).card) :
    ∃ i, C.val.closed (Finset.univ.erase i) := by
  obtain ⟨A, _, sub, _, closed, _, _, card, _⟩ : Splits C.val.closed Finset.univ :=
    C.val.binary C.val.univ_closed size
  obtain ⟨i, hi, out⟩ := Finset.exists_mem_notMem_of_card_lt_card (Nat.lt_of_succ_le card.le)
  have eq := Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨sub, out⟩)
    (Nat.le_of_succ_le_succ ((Finset.card_erase_add_one hi).trans card.symm).le)
  exact ⟨i, eq ▸ closed⟩

private theorem neighbor_unique (law : Lawful ξ l) (hx : Names C xs) {i j k : Fin m}
    (extreme : C.val.closed (Finset.univ.erase i))
    (a : (pairGraph M).Adj (xs i) (xs j)) (b : (pairGraph M).Adj (xs i) (xs k)) : j = k := by
  obtain ⟨nj, cj⟩ := (pair_adj_iff law hx i j).mp a
  obtain ⟨nk, ck⟩ := (pair_adj_iff law hx i k).mp b
  rcases UncountableModel.extreme_chain _ _ extreme cj ck (by simp) (by simp) with sub | sub
  · simpa [nj.symm] using sub (show j ∈ ({i,j} : Finset _) by simp)
  · symm
    simpa [nk.symm] using sub (show k ∈ ({i,k} : Finset _) by simp)

private theorem no_chart_cycle (law : Lawful ξ l) {v : M} (p : (pairGraph M).Walk v v)
    (hp : p.IsCycle) (hx : Names C xs) (cover : ∀ x ∈ p.support, x ∈ Set.range xs) : False := by
  classical
  induction m with
  | zero =>
    obtain ⟨i, _⟩ := cover _ p.start_mem_support
    exact i.elim0
  | succ m ih =>
    obtain ⟨a, ha⟩ := cover _ p.start_mem_support
    obtain ⟨b, hb⟩ := cover _ (p.getVert_mem_support 1)
    have ne : a ≠ b := fun e =>
      (p.adj_snd hp.not_nil).ne (ha.symm.trans ((congrArg xs e).trans hb))
    obtain ⟨i, extreme⟩ := removable C
      (Finset.one_lt_card.mpr ⟨a, Finset.mem_univ _, b, Finset.mem_univ _, ne⟩)
    by_cases onCycle : xs i ∈ p.support
    · -- Rotate to exhibit the two distinct neighbors of this vertex on the cycle.
      let q := p.rotate (xs i) onCycle
      have hq : q.IsCycle := hp.rotate onCycle
      have inside (n) := cover _ ((p.mem_support_rotate_iff _ onCycle).mp (q.getVert_mem_support n))
      obtain ⟨j, hj⟩ := inside 1
      obtain ⟨k, hk⟩ := inside (q.length - 1)
      have eq : j = k := neighbor_unique law hx extreme
        (by rw [hj]; exact q.adj_snd hq.not_nil)
        (by rw [hk]; exact (q.adj_penultimate hq.not_nil).symm)
      exact hq.snd_ne_penultimate (hj.symm.trans ((congrArg xs eq).trans hk))
    · -- Deleting this point gives a smaller named chart still covering the cycle.
      let D := law.namedChart C xs hx
      have closed : C.val.closed (Finset.univ.map i.succAboveEmb) := by
        rw [show Finset.univ.map i.succAboveEmb = Finset.univ.erase i by ext; simp]
        exact extreme
      have named : Names (D.restrict i.succAboveEmb closed).base (xs ∘ i.succAbove) :=
        ((diagram_of_names law hx).2 _ _ _).mpr (D.restrict_embeds i.succAboveEmb closed).fits
      apply ih named
      intro x h
      obtain ⟨j, rfl⟩ := cover x h
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (show j ≠ i from fun e => onCycle (e ▸ h))
      exact ⟨k, rfl⟩

/-- The graph of named pairs in any lawful reading is a tree. -/
theorem pair_tree (law : Lawful ξ l) : (pairGraph M).IsTree := by
  let := law.infinite
  refine ⟨⟨?_⟩, ?_⟩
  · intro x y
    obtain ⟨D, hD⟩ := exists_cover law ![x,y]
    obtain ⟨i, hi⟩ := hD (Set.mem_range_self 0)
    obtain ⟨j, hj⟩ := hD (Set.mem_range_self 1)
    change D.point i = x at hi
    change D.point j = y at hj
    rw [← hi, ← hj]
    exact (chart_reachable law D.occurs.1 i j).map (SimpleGraph.Hom.comap D.point (pairGraph M))
  · intro v p hp
    obtain ⟨D, hD⟩ := exists_cover law p.support.get
    rw [Set.range_list_get] at hD
    exact no_chart_cycle law p hp D.occurs.1 (fun _ h => hD h)

end VCSimpler.Reading
