module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! Long links in a subdivision of a simple graph. Isolated vertices are allowed. -/

@[expose] public section

namespace VCSimpler.FO.Subdivision

open SimpleGraph

variable {V E : Type*} {G : SimpleGraph V}

/-- Each core edge is represented once, with an arbitrary orientation. The paths
may intersect only at common endpoints, and parallel links are excluded. -/
structure Links (G : SimpleGraph V) (E : Type*) where
  src : E → V
  dst : E → V
  path : ∀ e, G.Walk (src e) (dst e)
  simple : ∀ e, (path e).IsPath
  unique : ∀ e f, (src e = src f ∧ dst e = dst f) ∨
    (src e = dst f ∧ dst e = src f) → e = f
  privateInterior : ∀ e f i j, 0 < i → i < (path e).length → j ≤ (path f).length →
    (path e).getVert i = (path f).getVert j → e = f
  cover : ∀ {x y}, G.Adj x y → ∃ e i j, i ≤ (path e).length ∧ j ≤ (path e).length ∧
    (i + 1 = j ∨ j + 1 = i) ∧ x = (path e).getVert i ∧ y = (path e).getVert j

namespace Links

variable (D : Links G E)

theorem interior_unique {e f : E} {i j : ℕ} (hi : 0 < i) (hil : i < (D.path e).length)
    (hj : j ≤ (D.path f).length) (h : (D.path e).getVert i = (D.path f).getVert j) :
    e = f ∧ i = j := by
  obtain rfl := D.privateInterior e f i j hi hil hj h
  exact ⟨rfl, (D.simple e).getVert_injOn hil.le hj h⟩

/-- Internal vertices have precisely the two neighbours displayed by the path. -/
theorem adj_interior_iff {e : E} {i : ℕ} (hi : 0 < i) (hil : i < (D.path e).length)
    (y : V) : G.Adj ((D.path e).getVert i) y ↔
    y = (D.path e).getVert (i - 1) ∨ y = (D.path e).getVert (i + 1) := by
  constructor
  · intro h
    obtain ⟨f, j, k, hj, _, hstep, heq, rfl⟩ := D.cover h
    obtain ⟨rfl, rfl⟩ := D.interior_unique hi hil hj heq
    rcases hstep with h' | h'
    · right; rw [h']
    · left; rw [show i - 1 = k by omega]
  · rintro (rfl | rfl)
    · have h := (D.path e).adj_getVert_succ (i := i - 1) (by omega)
      rw [Nat.sub_add_cancel hi] at h
      exact h.symm
    · exact (D.path e).adj_getVert_succ hil

/-- Alternating colours agree at shared ends since every length is even. -/
theorem isBipartite (even : ∀ e, (D.path e).length % 2 = 0) : G.IsBipartite := by
  classical
  let odd (x : V) := ∃ e i, i ≤ (D.path e).length ∧ i % 2 = 1 ∧ x = (D.path e).getVert i
  let c (x : V) : Fin 2 := if odd x then 1 else 0
  have val (e : E) (i : ℕ) (hi : i ≤ (D.path e).length) :
      (c ((D.path e).getVert i)).val = i % 2 := by
    by_cases ho : odd ((D.path e).getVert i)
    · have hc : c ((D.path e).getVert i) = 1 := by simp [c, ho]
      obtain ⟨f, j, hj, hodd, heq⟩ := ho
      have := even f
      obtain ⟨rfl, rfl⟩ := D.interior_unique (by omega : 0 < j)
        (by omega : j < (D.path f).length) hi heq.symm
      simp [hc, hodd]
    · have hn : i % 2 ≠ 1 := fun h => ho ⟨e, i, hi, h, rfl⟩
      simp [c, ho, show i % 2 = 0 by omega]
  refine ⟨Coloring.mk c ?_⟩
  intro x y h heq
  obtain ⟨e, i, j, hi, hj, step, rfl, rfl⟩ := D.cover h
  have := congrArg Fin.val heq
  rw [val e i hi, val e j hj] at this
  omega

/-- A vertex set in which every vertex has two distinct neighbours in the set. -/
def Thick (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, G.Adj x y ∧ G.Adj x z ∧ y ≠ z

theorem cycle_thick {a : V} {p : G.Walk a a} (hp : p.IsCycle) :
    Thick G {x | x ∈ p.support.tail} := by
  classical
  intro x hx
  have hx' : x ∈ p.support := List.mem_of_mem_tail hx
  let q := p.rotate x hx'
  have hq : q.IsCycle := (Walk.isCycle_rotate hx').mpr hp
  have mem (y : V) (hy : y ∈ q.support) : y ∈ p.support.tail := by
    apply (p.support_rotate x hx').perm.mem_iff.mp
    rcases (q.mem_support_iff).mp hy with rfl | h
    · exact q.end_mem_tail_support hq.not_nil
    · exact h
  exact ⟨q.snd, mem _ (q.getVert_mem_support _), q.penultimate, mem _ (q.getVert_mem_support _),
    q.adj_snd hq.not_nil, (q.adj_penultimate hq.not_nil).symm, hq.snd_ne_penultimate⟩


variable {S : Set V} {e : E}

/-- All vertices of the link belong to the set. -/
def Full (S : Set V) (e : E) : Prop :=
  ∀ i ≤ (D.path e).length, (D.path e).getVert i ∈ S

theorem full_of_interior (hS : Thick G S) {i : ℕ} (hi : 0 < i)
    (hil : i < (D.path e).length) (hx : (D.path e).getVert i ∈ S) : D.Full S e := by
  have step (j : ℕ) (hj : 0 < j) (hjl : j < (D.path e).length)
      (hm : (D.path e).getVert j ∈ S) :
      (D.path e).getVert (j - 1) ∈ S ∧ (D.path e).getVert (j + 1) ∈ S := by
    obtain ⟨y, hy, z, hz, hxy, hxz, hne⟩ := hS _ hm
    rw [D.adj_interior_iff hj hjl] at hxy hxz
    grind
  intro j hj
  rcases le_total i j with h | h
  · induction j, h using Nat.le_induction with
    | base => exact hx
    | succ j h ih => exact (step j (by omega) hj (ih (by omega))).2
  · suffices ∀ n ≤ i, (D.path e).getVert (i - n) ∈ S by
      simpa [Nat.sub_sub_self h] using this (i - j) (by omega)
    intro n hn
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [← Nat.sub_sub]
      exact (step _ (by omega) (by omega) (ih (by omega))).1

def End (e : E) (x : V) : Prop := x = D.src e ∨ x = D.dst e

theorem end_index {x : V} (h : D.End e x) :
    ∃ i, (i = 0 ∨ i = (D.path e).length) ∧ x = (D.path e).getVert i := by
  rcases h with rfl | rfl
  · exact ⟨0, .inl rfl, (D.path e).getVert_zero.symm⟩
  · exact ⟨_, .inr rfl, (D.path e).getVert_length.symm⟩

theorem end_ne_interior {x : V} {f : E} (h : D.End f x) {i : ℕ}
    (hi : 0 < i) (hil : i < (D.path e).length) : x ≠ (D.path e).getVert i := by
  obtain ⟨j, hj, rfl⟩ := D.end_index h
  intro eq
  obtain ⟨rfl, rfl⟩ := D.interior_unique hi hil (by omega : j ≤ (D.path f).length) eq.symm
  omega

theorem ends_ne (hl : 0 < (D.path e).length) : D.src e ≠ D.dst e := by
  intro h
  have := (D.simple e).getVert_injOn (Nat.zero_le _) (Nat.le_refl (D.path e).length)
    ((D.path e).getVert_zero.trans (h.trans (D.path e).getVert_length.symm))
  omega

variable (long : ∀ e, 2 ≤ (D.path e).length)
include long

theorem full_of_step (hS : Thick G S) {i j : ℕ} (hi : i ≤ (D.path e).length)
    (hj : j ≤ (D.path e).length) (step : i + 1 = j ∨ j + 1 = i)
    (hx : (D.path e).getVert i ∈ S) (hy : (D.path e).getVert j ∈ S) : D.Full S e := by
  have := long e
  by_cases h : 0 < i ∧ i < (D.path e).length
  · exact D.full_of_interior hS h.1 h.2 hx
  · exact D.full_of_interior hS (by omega) (by omega) hy

/-- At a link endpoint the set must continue along a different link. -/
theorem other_link (hS : Thick G S) {x : V} (hx : x ∈ S) (he : D.End e x) :
    ∃ f, f ≠ e ∧ D.End f x ∧ D.Full S f := by
  obtain ⟨k, hk, heq⟩ := D.end_index he
  obtain ⟨y, hy, z, hz, hxy, hxz, hne⟩ := hS x hx
  let next := (D.path e).getVert (if k = 0 then 1 else k - 1)
  obtain ⟨w, hw, hxw, hn⟩ : ∃ w ∈ S, G.Adj x w ∧ w ≠ next := by
    by_cases h : y = next
    · exact ⟨z, hz, hxz, h ▸ hne.symm⟩
    · exact ⟨y, hy, hxy, h⟩
  obtain ⟨f, i, j, hi, hj, step, hxi, hwj⟩ := D.cover hxw
  refine ⟨f, ?_, ?_, D.full_of_step long hS hi hj step (hxi ▸ hx) (hwj ▸ hw)⟩
  · rintro rfl
    have eq := (D.simple f).getVert_injOn hi (show k ≤ (D.path f).length by omega)
      (hxi.symm.trans heq)
    apply hn
    unfold next
    rw [← show j = (if k = 0 then 1 else k - 1) by split <;> omega]
    exact hwj
  · by_cases h : i = 0 ∨ i = (D.path f).length
    · rcases h with rfl | rfl
      · exact .inl (hxi.trans (D.path f).getVert_zero)
      · exact .inr (hxi.trans (D.path f).getVert_length)
    · exact False.elim (D.end_ne_interior he (by omega) (by omega) hxi)


theorem three_links (hS : Thick G S) (hne : S.Nonempty) :
    ∃ e f g, e ≠ f ∧ e ≠ g ∧ f ≠ g ∧ D.Full S e ∧ D.Full S f ∧ D.Full S g ∧
      D.End f (D.src e) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, _, _, hxy, _⟩ := hS x hx
  obtain ⟨e, i, j, hi, hj, step, rfl, rfl⟩ := D.cover hxy
  have he := D.full_of_step long hS hi hj step hx hy
  have hs : D.src e ∈ S := by simpa using he 0 (Nat.zero_le _)
  have ht : D.dst e ∈ S := by simpa using he _ (Nat.le_refl _)
  obtain ⟨f, hf, hsf, hF⟩ := D.other_link long hS hs (e := e) (.inl rfl)
  obtain ⟨g, hg, htg, hG⟩ := D.other_link long hS ht (e := e) (.inr rfl)
  refine ⟨e, f, g, hf.symm, hg.symm, ?_, he, hF, hG, hsf⟩
  rintro rfl
  have hne' := D.ends_ne (e := e) (by have := long e; omega)
  apply hf.symm
  apply D.unique
  unfold End at hsf htg
  grind

omit long in
theorem full_ends (h : D.Full S e) : D.src e ∈ S ∧ D.dst e ∈ S := by
  exact ⟨by simpa using h 0 (Nat.zero_le _), by simpa using h _ (Nat.le_refl _)⟩

theorem third_end {f : E} (h : e ≠ f) (hs : D.End f (D.src e)) :
    ∃ z, D.End f z ∧ z ≠ D.src e ∧ z ≠ D.dst e := by
  have hn := D.ends_ne (e := f) (by have := long f; omega)
  rcases hs with h' | h'
  · exact ⟨D.dst f, .inr rfl, by grind, fun he => h (D.unique e f (.inl ⟨h', he.symm⟩))⟩
  · exact ⟨D.src f, .inl rfl, by grind, fun he => h (D.unique e f (.inr ⟨h', he.symm⟩))⟩

omit long
open scoped Classical in
/-- The internal vertices, without either endpoint. -/
noncomputable def inside (e : E) : Finset V :=
  (Finset.Ioo 0 (D.path e).length).image (D.path e).getVert

theorem mem_inside {x : V} : x ∈ D.inside e ↔
    ∃ i, (0 < i ∧ i < (D.path e).length) ∧ (D.path e).getVert i = x := by
  classical
  simp [inside]

theorem card_inside (e : E) : (D.inside e).card = (D.path e).length - 1 := by
  classical
  unfold inside
  rw [Finset.card_image_of_injOn]
  · simp [Nat.card_Ioo]
  · intro i hi j hj h
    exact (D.simple e).getVert_injOn (Finset.mem_Ioo.mp hi).2.le (Finset.mem_Ioo.mp hj).2.le h

theorem disjoint_inside {f : E} (h : e ≠ f) : Disjoint (D.inside e) (D.inside f) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, ⟨hi, hil⟩, rfl⟩ := D.mem_inside.mp hx
  obtain ⟨j, hj, eq⟩ := D.mem_inside.mp hy
  exact h (D.interior_unique hi hil hj.2.le eq.symm).1

theorem end_not_mem {x : V} {f : E} (h : D.End f x) : x ∉ D.inside e := by
  intro hx
  obtain ⟨i, ⟨hi, hil⟩, eq⟩ := D.mem_inside.mp hx
  exact D.end_ne_interior h hi hil eq.symm


include long

/-- A finite nonempty set of minimum internal degree two pays for three links,
including three distinct endpoints. Extra edges in the set are harmless. -/
theorem three_lengths_le_card (T : Finset V) (hS : Thick G (T : Set V)) (hne : T.Nonempty) :
    ∃ e f g, e ≠ f ∧ e ≠ g ∧ f ≠ g ∧
      (D.path e).length + (D.path f).length + (D.path g).length ≤ T.card := by
  classical
  obtain ⟨e, f, g, hef, heg, hfg, he, hf, hg, hs⟩ := D.three_links long hS hne
  obtain ⟨z, hz, hzs, hzt⟩ := D.third_end long hef hs
  have hst := D.ends_ne (e := e) (by have := long e; omega)
  have hzT : z ∈ T := by
    rcases hz with rfl | rfl
    · exact (D.full_ends hf).1
    · exact (D.full_ends hf).2
  let U := D.inside e ∪ D.inside f ∪ D.inside g
  have sub {a : E} (ha : D.Full (T : Set V) a) : D.inside a ⊆ T := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := D.mem_inside.mp hx
    exact ha i hi.2.le
  have hU : U ⊆ T := Finset.union_subset (Finset.union_subset (sub he) (sub hf)) (sub hg)
  have outside {a : E} {x : V} (ha : D.End a x) : x ∉ U := by
    simp only [U, Finset.mem_union, D.end_not_mem ha, or_self, not_false_eq_true]
  have hsU := outside (a := e) (x := D.src e) (.inl rfl)
  have htU := outside (a := e) (x := D.dst e) (.inr rfl)
  have hzU := outside hz
  have hcard : U.card = (D.path e).length - 1 + ((D.path f).length - 1) +
      ((D.path g).length - 1) := by
    unfold U
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨D.disjoint_inside heg, D.disjoint_inside hfg⟩),
      Finset.card_union_of_disjoint (D.disjoint_inside hef),
      D.card_inside, D.card_inside, D.card_inside]
  have bound : (insert z (insert (D.src e) (insert (D.dst e) U))).card ≤ T.card :=
    Finset.card_le_card (Finset.insert_subset hzT (Finset.insert_subset (D.full_ends he).1
      (Finset.insert_subset (D.full_ends he).2 hU)))
  rw [Finset.card_insert_of_notMem (by simp [hzs, hzt, hzU]),
    Finset.card_insert_of_notMem (by simp [hst, hsU]), Finset.card_insert_of_notMem htU] at bound
  exact ⟨e, f, g, hef, heg, hfg, by omega⟩

/-- Every cycle has length at least the sum of three distinct core edge lengths. -/
theorem three_lengths_le_cycle {a : V} {p : G.Walk a a} (hp : p.IsCycle) :
    ∃ e f g, e ≠ f ∧ e ≠ g ∧ f ≠ g ∧
      (D.path e).length + (D.path f).length + (D.path g).length ≤ p.length := by
  classical
  have hS : Thick G (p.support.tail.toFinset : Set V) := by
    simpa using cycle_thick hp
  have hne : p.support.tail.toFinset.Nonempty :=
    ⟨a, List.mem_toFinset.mpr (p.end_mem_tail_support hp.not_nil)⟩
  have h := D.three_lengths_le_card long _ hS hne
  rwa [List.toFinset_card_of_nodup hp.support_nodup, List.length_tail, p.length_support,
    Nat.add_sub_cancel] at h

omit long

/-- Girth at least three times the shortest allowed link length, stated for
all cycles so that it applies without a cyclicity assumption. -/
theorem cycle_length_ge {L : ℕ} (hL : 2 ≤ L) (h : ∀ e, L ≤ (D.path e).length)
    {a : V} {p : G.Walk a a} (hp : p.IsCycle) : 3 * L ≤ p.length := by
  obtain ⟨e, f, g, _, _, _, hsum⟩ := D.three_lengths_le_cycle (fun e => hL.trans (h e)) hp
  have := h e
  have := h f
  have := h g
  omega


/-- A vertex of the underlying core, as opposed to a subdivision point. -/
def Core (x : V) : Prop := ∃ e, D.End e x

/-- Read a link from either end. -/
def read (e : E) (back : Bool) (i : ℕ) : V :=
  (D.path e).getVert (if back then (D.path e).length - i else i)

theorem read_end (e : E) (b : Bool) : D.Core (D.read e b (D.path e).length) := by
  refine ⟨e, ?_⟩
  cases b <;> simp [read, End]

theorem read_internal {b : Bool} {i : ℕ} (hi : 0 < i) (hil : i < (D.path e).length) :
    ¬ D.Core (D.read e b i) := by
  rintro ⟨f, hf⟩
  unfold read at hf
  exact D.end_ne_interior (e := e) hf (i := if b then (D.path e).length - i else i)
    (by split <;> omega) (by split <;> omega) rfl

theorem read_step {b : Bool} {i : ℕ} (hi : 0 < i) (hil : i < (D.path e).length)
    {y : V} (h : G.Adj (D.read e b i) y) :
    y = D.read e b (i - 1) ∨ y = D.read e b (i + 1) := by
  cases b
  · exact (D.adj_interior_iff hi hil y).mp h
  · simp only [read, ↓reduceIte] at h ⊢
    rw [show (D.path e).length - (i - 1) = (D.path e).length - i + 1 by omega,
      ← Nat.sub_sub]
    exact ((D.adj_interior_iff (e := e) (i := (D.path e).length - i)
      (by omega) (by omega) y).mp h).symm

/-- A path between core vertices follows its first link all the way to the far end. -/
theorem first_link {x y : V} {p : G.Walk x y} (hp : p.IsPath) (hn : 0 < p.length)
    (hx : D.Core x) (hy : D.Core y) :
    ∃ e b, (D.path e).length ≤ p.length ∧
      ∀ i ≤ (D.path e).length, p.getVert i = D.read e b i := by
  obtain ⟨f, hf⟩ := hx
  obtain ⟨e, j, k, hj, hk, step, eq, eq'⟩ := D.cover (p.adj_getVert_succ (i := 0) hn)
  have ends : j = 0 ∨ j = (D.path e).length := by
    by_contra h
    exact D.end_ne_interior hf (by omega) (by omega) (p.getVert_zero.symm.trans eq)
  obtain ⟨b, h0, h1⟩ : ∃ b, p.getVert 0 = D.read e b 0 ∧ p.getVert 1 = D.read e b 1 := by
    rcases ends with h | h
    · refine ⟨false, ?_, ?_⟩
      · simpa [read, h] using eq
      · simpa [read, show k = 1 by omega] using eq'
    · refine ⟨true, ?_, ?_⟩
      · simpa [read, h] using eq
      · simpa [read, show k = (D.path e).length - 1 by omega] using eq'
  have follow (i : ℕ) (hi : i ≤ (D.path e).length) (hip : i ≤ p.length) :
      p.getVert i = D.read e b i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      match i with
      | 0 => exact h0
      | 1 => exact h1
      | n + 2 =>
        have ha := p.adj_getVert_succ (i := n + 1) hip
        rw [ih (n+1) (by omega) (by omega) (by omega)] at ha
        rcases D.read_step (by omega) hi ha with h | h
        · have eqn : p.getVert (n+2) = p.getVert n :=
            h.trans (ih n (by omega) (by omega) (by omega)).symm
          have := hp.getVert_injOn hip (show n ≤ p.length by omega) eqn
          omega
        · exact h
  have le : (D.path e).length ≤ p.length := by
    by_contra! h
    apply D.read_internal (b := b) hn h
    rwa [← follow p.length h.le le_rfl, p.getVert_length]
  exact ⟨e, b, le, fun i hi => follow i hi (hi.trans le)⟩

/-- Below twice the minimum length, a simple core-to-core path is a displayed
link, with equality of the entire vertex sequence up to orientation. -/
theorem short_path {L : ℕ} (h : ∀ e, L ≤ (D.path e).length)
    {x y : V} {p : G.Walk x y} (hp : p.IsPath) (hn : 0 < p.length)
    (hx : D.Core x) (hy : D.Core y) (short : p.length < 2 * L) :
    ∃ e b, p.length = (D.path e).length ∧
      ∀ i ≤ p.length, p.getVert i = D.read e b i := by
  obtain ⟨e, b, le, follow⟩ := D.first_link hp hn hx hy
  have eq : p.length = (D.path e).length := by
    by_contra hne
    have hc : D.Core (p.getVert (D.path e).length) := by
      rw [follow _ le_rfl]
      exact D.read_end e b
    obtain ⟨f, _, hf, _⟩ := D.first_link (hp.drop (D.path e).length)
      (by rw [Walk.drop_length]; omega) hc hy
    rw [Walk.drop_length] at hf
    have := h e
    have := h f
    omega
  exact ⟨e, b, eq, fun i hi => follow i (hi.trans eq.le)⟩


/-- Degree at least three, expressed without local finiteness. -/
def Hub (G : SimpleGraph V) (x : V) : Prop :=
  ∃ u v w, G.Adj x u ∧ G.Adj x v ∧ G.Adj x w ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w

theorem core_of_hub {x : V} (hx : Hub G x) : D.Core x := by
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := hx
  obtain ⟨e, i, _, hi, _, _, rfl, _⟩ := D.cover hu
  by_cases h : i = 0 ∨ i = (D.path e).length
  · rcases h with rfl | rfl
    · exact ⟨e, .inl (D.path e).getVert_zero⟩
    · exact ⟨e, .inr (D.path e).getVert_length⟩
  · have iff := D.adj_interior_iff (e := e) (i := i) (by omega) (by omega)
    rw [iff] at hu hv hw
    grind

/-- The four link lengths in the graph coding. -/
def Allowed (L n : ℕ) : Prop := ∃ k : ℕ, k ≤ 3 ∧ n = L + 2 * k

/-- Specialization to the graph coding, including the absence of unintended
links between hubs. The girth clause quantifies over all simple cycles. -/
theorem coding_graph {L : ℕ} (large : 8 ≤ L) (even : L % 2 = 0)
    (lengths : ∀ e, Allowed L (D.path e).length) :
    G.IsBipartite ∧
    (∀ {a : V} {p : G.Walk a a}, p.IsCycle → 3 * L ≤ p.length) ∧
    (∀ {x y : V} {p : G.Walk x y}, p.IsPath → Hub G x → Hub G y → Allowed L p.length →
      ∃ e b, p.length = (D.path e).length ∧
        ∀ i ≤ p.length, p.getVert i = D.read e b i) := by
  have lower (e : E) : L ≤ (D.path e).length := by
    obtain ⟨k, _, hk⟩ := lengths e
    omega
  refine ⟨D.isBipartite ?_, fun hp => D.cycle_length_ge (by omega) lower hp, ?_⟩
  · intro e
    obtain ⟨k, _, hk⟩ := lengths e
    omega
  · intro x y p hp hx hy hlen
    obtain ⟨k, hk, heq⟩ := hlen
    exact D.short_path lower hp (by omega) (D.core_of_hub hx) (D.core_of_hub hy) (by omega)

end Links
end VCSimpler.FO.Subdivision
