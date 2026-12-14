module

public import VCSimpler.FO.Subdivision

/-! Recover core vertices and labelled core edges using finite adjacency witnesses. -/

@[expose] public section

namespace VCSimpler.FO.Subdivision.Links

open SimpleGraph

variable {V E : Type*} {G : SimpleGraph V} {x y : V} {L n : ℕ}

/-- Three distinct incident links at every core vertex. -/
def Branching (D : Links G E) : Prop :=
  ∀ x, D.Core x → ∃ e f g, D.End e x ∧ D.End f x ∧ D.End g x ∧ e ≠ f ∧ e ≠ g ∧ f ≠ g

/-- At a locally finite vertex the three witnesses express the usual degree bound. -/
theorem hub_iff_degree [Fintype (G.neighborSet x)] : Hub G x ↔ 3 ≤ G.degree x := by
  change Hub G x ↔ 2 < (G.neighborFinset x).card
  simp only [Finset.two_lt_card_iff, mem_neighborFinset, Hub]

variable (D : Links G E)

theorem adjacent_inside {e : E} (hl : 2 ≤ (D.path e).length) (hx : D.End e x) :
    ∃ y ∈ D.inside e, G.Adj x y := by
  have hn : ¬ (D.path e).Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  rcases hx with rfl | rfl
  · exact ⟨_, D.mem_inside.mpr ⟨1, ⟨by decide, hl⟩, rfl⟩, (D.path e).adj_snd hn⟩
  · exact ⟨_, D.mem_inside.mpr ⟨(D.path e).length - 1, ⟨by omega, by omega⟩, rfl⟩,
      ((D.path e).adj_penultimate hn).symm⟩

theorem hub_iff_core (long : ∀ e, 2 ≤ (D.path e).length) (branch : D.Branching) :
    Hub G x ↔ D.Core x := by
  refine ⟨D.core_of_hub, fun hx => ?_⟩
  obtain ⟨e, f, g, he, hf, hg, hef, heg, hfg⟩ := branch x hx
  obtain ⟨u, hu, hau⟩ := D.adjacent_inside (long e) he
  obtain ⟨v, hv, hav⟩ := D.adjacent_inside (long f) hf
  obtain ⟨w, hw, haw⟩ := D.adjacent_inside (long g) hg
  have ne {a b : E} {r s : V} (h : a ≠ b) (hr : r ∈ D.inside a) (hs : s ∈ D.inside b) :
      r ≠ s := by
    rintro rfl
    exact Finset.disjoint_left.mp (D.disjoint_inside h) hr hs
  exact ⟨u, v, w, hau, hav, haw, ne hef hu hv, ne heg hu hw, ne hfg hv hw⟩

theorem degree_ge_three_iff_core [Fintype (G.neighborSet x)]
    (long : ∀ e, 2 ≤ (D.path e).length) (branch : D.Branching) :
    3 ≤ G.degree x ↔ D.Core x :=
  hub_iff_degree.symm.trans (D.hub_iff_core long branch)

/-- Graph-only test. Both endpoints are verified by three adjacency witnesses. -/
def LinkTest (G : SimpleGraph V) (n : ℕ) (x y : V) : Prop :=
  Hub G x ∧ Hub G y ∧ ∃ p : G.Walk x y, p.IsPath ∧ p.length = n

/-- Explicit finite witness using only equality and consecutive adjacency. -/
theorem linkTest_iff_list : LinkTest G n x y ↔ Hub G x ∧ Hub G y ∧
    ∃ (l : List V) (h : l ≠ []), l.length = n + 1 ∧ l.head h = x ∧ l.getLast h = y ∧
      l.Nodup ∧ l.IsChain G.Adj := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.support, p.support_ne_nil, p.length_support, p.head_support,
      p.getLast_support, hp.support_nodup, p.isChain_adj_support⟩
  · rintro ⟨l, hl, len, rfl, rfl, nd, chain⟩
    exact ⟨Walk.ofSupport l hl chain, Walk.IsPath.mk' (by simpa using nd),
      by simp [Walk.length_ofSupport, len]⟩

/-- The underlying unordered pair and its length in the supplied subdivision. -/
def Label (n : ℕ) (x y : V) : Prop :=
  ∃ e, (D.path e).length = n ∧
    ((x = D.src e ∧ y = D.dst e) ∨ (x = D.dst e ∧ y = D.src e))

theorem label_of_linkTest (lower : ∀ e, L ≤ (D.path e).length)
    (pos : 0 < n) (short : n < 2 * L) (h : LinkTest G n x y) : D.Label n x y := by
  obtain ⟨hx, hy, p, hp, rfl⟩ := h
  obtain ⟨e, b, len, follow⟩ :=
    D.short_path lower hp pos (D.core_of_hub hx) (D.core_of_hub hy) short
  have a := follow 0 (Nat.zero_le _)
  have c := follow _ (Nat.le_refl _)
  rw [p.getVert_zero] at a
  rw [p.getVert_length, len] at c
  refine ⟨e, len.symm, ?_⟩
  cases b
  · left; simpa [read] using And.intro a c
  · right; simpa [read] using And.intro a c

theorem linkTest_of_label (long : ∀ e, 2 ≤ (D.path e).length) (branch : D.Branching)
    (h : D.Label n x y) : LinkTest G n x y := by
  obtain ⟨e, rfl, h⟩ := h
  have hs := (D.hub_iff_core long branch (x := D.src e)).mpr ⟨e, .inl rfl⟩
  have ht := (D.hub_iff_core long branch (x := D.dst e)).mpr ⟨e, .inr rfl⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hs, ht, D.path e, D.simple e, rfl⟩
  · exact ⟨ht, hs, (D.path e).reverse, (D.simple e).reverse, Walk.length_reverse _⟩


/-- Exact recovery for every positive length below the two-link threshold. -/
theorem linkTest_iff_label (hL : 2 ≤ L) (lower : ∀ e, L ≤ (D.path e).length)
    (branch : D.Branching) (pos : 0 < n) (short : n < 2 * L) :
    LinkTest G n x y ↔ D.Label n x y :=
  ⟨D.label_of_linkTest lower pos short, D.linkTest_of_label (fun e => hL.trans (lower e)) branch⟩

theorem label_unique {m : ℕ} (h : D.Label n x y) (h' : D.Label m x y) : n = m := by
  obtain ⟨e, rfl, he⟩ := h
  obtain ⟨f, rfl, hf⟩ := h'
  have eq : e = f := D.unique e f (by grind)
  rw [eq]

/-- Extended degree formulation for arbitrary, possibly infinite, neighbourhoods. -/
theorem encard_ge_three_iff_core (long : ∀ e, 2 ≤ (D.path e).length) (branch : D.Branching) :
    3 ≤ (G.neighborSet x).encard ↔ D.Core x := by
  rw [← D.hub_iff_core long branch]
  constructor
  · intro h
    obtain ⟨s, hs, he⟩ := Set.exists_subset_encard_eq h
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.encard_eq_three.mp he
    exact ⟨a, b, c, hs (by simp), hs (by simp), hs (by simp), hab, hac, hbc⟩
  · rintro ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
    have sub : ({a, b, c} : Set V) ⊆ G.neighborSet x := by
      simp [Set.insert_subset_iff, ha, hb, hc]
    exact (Set.encard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩).symm.le.trans
      (Set.encard_mono sub)

/-- Two distinct shortest-link neighbours witness the owner sort. -/
def XTest (G : SimpleGraph V) (L : ℕ) (x : V) : Prop :=
  ∃ y z, y ≠ z ∧ LinkTest G L x y ∧ LinkTest G L x z

/-- One of the three longer lengths witnesses the coloured sort. -/
def YTest (G : SimpleGraph V) (L : ℕ) (x : V) : Prop :=
  ∃ y n, Allowed L n ∧ L < n ∧ LinkTest G n x y

section Maps

variable {W : Type*} {H : SimpleGraph W} {f : G →g H}

theorem Hub.map (h : Hub G x) (hf : Function.Injective f) : Hub H (f x) := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := h
  exact ⟨_, _, _, f.map_rel ha, f.map_rel hb, f.map_rel hc,
    hf.ne hab, hf.ne hac, hf.ne hbc⟩

theorem LinkTest.map (h : LinkTest G n x y) (hf : Function.Injective f) :
    LinkTest H n (f x) (f y) := by
  obtain ⟨hx, hy, p, hp, rfl⟩ := h
  exact ⟨hx.map hf, hy.map hf, p.map f, hp.map hf, p.length_map f⟩

theorem XTest.map (h : XTest G L x) (hf : Function.Injective f) : XTest H L (f x) := by
  obtain ⟨y, z, hne, hy, hz⟩ := h
  exact ⟨_, _, hf.ne hne, hy.map hf, hz.map hf⟩

theorem YTest.map (h : YTest G L x) (hf : Function.Injective f) : YTest H L (f x) := by
  obtain ⟨y, n, hn, hl, hy⟩ := h
  exact ⟨_, n, hn, hl, hy.map hf⟩

/-- The target needs no branching assumption for preservation of short labels. -/
theorem Label.map {F : Type*} {D : Links G E} (h : D.Label n x y)
    (hf : Function.Injective f) (target : Links H F)
    (long : ∀ e, 2 ≤ (D.path e).length) (branch : D.Branching)
    (lower : ∀ e, L ≤ (target.path e).length) (pos : 0 < n) (short : n < 2 * L) :
    target.Label n (f x) (f y) :=
  target.label_of_linkTest lower pos short ((D.linkTest_of_label long branch h).map hf)

end Maps

section Coding

variable (large : 8 ≤ L) (lower : ∀ e, L ≤ (D.path e).length) (branch : D.Branching)
include large lower branch

theorem allowed_test_iff (hn : Allowed L n) : LinkTest G n x y ↔ D.Label n x y := by
  obtain ⟨k, hk, rfl⟩ := hn
  exact D.linkTest_iff_label (by omega) lower branch (by omega) (by omega)

theorem incident_iff (hn : Allowed L n) :
    (∃ y, LinkTest G n x y) ↔ ∃ e, D.End e x ∧ (D.path e).length = n := by
  simp only [D.allowed_test_iff large lower branch hn, Label]
  constructor
  · rintro ⟨y, e, h, he⟩
    exact ⟨e, by unfold End; grind, h⟩
  · rintro ⟨e, (hx | hx), h⟩
    · exact ⟨_, e, h, .inl ⟨hx, rfl⟩⟩
    · exact ⟨_, e, h, .inr ⟨hx, rfl⟩⟩

theorem xTest_iff : XTest G L x ↔ ∃ y z, y ≠ z ∧ D.Label L x y ∧ D.Label L x z := by
  have hl : Allowed L L := ⟨0, by decide, by simp⟩
  simp only [XTest, D.allowed_test_iff large lower branch hl]

theorem yTest_iff : YTest G L x ↔ ∃ y n, Allowed L n ∧ L < n ∧ D.Label n x y := by
  unfold YTest
  exact exists_congr fun y => exists_congr fun n => and_congr_right fun hn =>
    and_congr_right fun _ => D.allowed_test_iff large lower branch hn

end Coding
end VCSimpler.FO.Subdivision.Links
