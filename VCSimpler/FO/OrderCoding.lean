module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Order.WellFounded

/-! # Order markers and increasing graph presentations

An order is coded by its strict comparisons. Each answer may use a different
finite initial segment at each input. Graphs use the product topology on
adjacency tables, so the results also apply to symmetric loopless tables.
-/

@[expose] public section

namespace VCSimpler.FO.OrderCoding

open Filter Topology

abbrev Bits := (ℕ × ℕ) → Bool
abbrev Graph := ℕ → ℕ → Bool

def Before (b : Bits) (i j : ℕ) : Prop := b (i, j) = true

def orders : Set Bits := {b | IsStrictTotalOrder ℕ (Before b)}

abbrev OrderCode := ↥orders

private theorem eventually_same {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] {f : X → Y} (hf : Continuous f) (x : X) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  refine hf.continuousAt.eventually (show ∀ᶠ z in 𝓝 (f x), z = f x from ?_)
  rw [nhds_discrete]
  exact eventually_pure.mpr rfl

/-- Each order law can be checked on at most three comparison bits. -/
theorem isClosed_orders : IsClosed orders := by
  apply isClosed_of_closure_subset
  intro b hb
  have freq := mem_closure_iff_frequently.mp hb
  have bit (i j : ℕ) : ∀ᶠ c in 𝓝 b, Before c i j ↔ Before b i j :=
    (eventually_same (continuous_apply (i,j)) b).mono fun _ h => iff_of_eq (congrArg (· = true) h)
  change IsStrictTotalOrder ℕ (Before b)
  refine { trichotomous := ?_, irrefl := ?_, trans := ?_ }
  · intro i j hij hji
    obtain ⟨c, hc, e, f⟩ := (freq.and_eventually ((bit i j).and (bit j i))).exists
    let : IsStrictTotalOrder ℕ (Before c) := hc
    exact Std.Trichotomous.trichotomous (r := Before c) i j (mt e.mp hij) (mt f.mp hji)
  · intro i hii
    obtain ⟨c, hc, e⟩ := (freq.and_eventually (bit i i)).exists
    let : IsStrictTotalOrder ℕ (Before c) := hc
    exact Std.Irrefl.irrefl i (e.mpr hii)
  · intro i j k hij hjk
    obtain ⟨c, hc, e, f, g⟩ :=
      (freq.and_eventually ((bit i j).and ((bit j k).and (bit i k)))).exists
    let : IsStrictTotalOrder ℕ (Before c) := hc
    exact g.mp (IsTrans.trans i j k (e.mpr hij) (f.mpr hjk))

theorem isCompact_orders : IsCompact orders := isClosed_orders.isCompact

instance : CompactSpace OrderCode := isCompact_iff_compactSpace.mp isCompact_orders

def Agree (n : ℕ) (J K : OrderCode) : Prop :=
  ∀ i < n, ∀ j < n, J.val (i,j) = K.val (i,j)

theorem Agree.mono {m n : ℕ} {J K : OrderCode} (h : Agree n J K) (le : m ≤ n) :
    Agree m J K := fun i hi j hj => h i (hi.trans_le le) j (hj.trans_le le)

theorem eventually_agree (J : OrderCode) (n : ℕ) : ∀ᶠ K in 𝓝 J, Agree n J K := by
  unfold Agree
  simp only [← Finset.mem_range]
  exact (eventually_all_finset _).mpr fun i _ => (eventually_all_finset _).mpr fun j _ =>
    (eventually_same ((continuous_apply (i,j)).comp continuous_subtypeVal) J).mono
      fun _ e => e.symm

def FiniteUse {α : Type*} (f : OrderCode → α) : Prop :=
  ∀ J, ∃ n, ∀ K, Agree n J K → f K = f J

theorem FiniteUse.continuous {α : Type*} [TopologicalSpace α] {f : OrderCode → α}
    (h : FiniteUse f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun J => ?_
  obtain ⟨n, hn⟩ := h J
  exact tendsto_nhds_of_eventually_eq ((eventually_agree J n).mono hn)

/-- Package the conclusions for reuse with different marker tests. -/
structure Embeds (G : OrderCode → Graph) : Prop where
  continuous : Continuous G
  injective : Function.Injective G
  closedEmbedding : IsClosedEmbedding G
  compact_range : IsCompact (Set.range G)

theorem embeds_of_tests (G : OrderCode → Graph)
    (finite : ∀ i j, FiniteUse fun J => G J i j)
    (test : Graph → Bits) (read : ∀ J, test (G J) = J.val) : Embeds G := by
  have hc : Continuous G := continuous_pi fun i => continuous_pi fun j =>
    (finite i j).continuous
  have hi : Function.Injective G := fun J K e =>
    Subtype.ext ((read J).symm.trans ((congrArg test e).trans (read K)))
  exact ⟨hc, hi, hc.isClosedEmbedding hi, isCompact_range hc⟩

theorem embeds_of_marked_bits (G : OrderCode → Graph)
    (finite : ∀ i j, FiniteUse fun J => G J i j)
    (pair : ℕ × ℕ → ℕ × ℕ)
    (read : ∀ J p, G J (pair p).1 (pair p).2 = J.val p) : Embeds G :=
  embeds_of_tests G finite (fun g p => g (pair p).1 (pair p).2) fun J => funext (read J)

/-- A second query may depend on the first answer. -/
theorem FiniteUse.bind {α β : Type*} {f : OrderCode → α} (hf : FiniteUse f)
    {g : α → OrderCode → β} (hg : ∀ a, FiniteUse (g a)) :
    FiniteUse fun J => g (f J) J := by
  intro J
  obtain ⟨m, hm⟩ := hf J
  obtain ⟨n, hn⟩ := hg (f J) J
  refine ⟨max m n, fun K h => ?_⟩
  dsimp only
  rw [hm K (h.mono (le_max_left ..))]
  exact hn K (h.mono (le_max_right ..))

theorem finite_prefix {α : Type*} {f : OrderCode → ℕ → α}
    (hf : ∀ i, FiniteUse fun J => f J i) (J : OrderCode) (k : ℕ) :
    ∃ n, ∀ K, Agree n J K → ∀ i < k, f K i = f J i := by
  choose n hn using fun i => hf i J
  refine ⟨(Finset.range k).sup n, fun K h i hi => hn i K (h.mono ?_)⟩
  exact Finset.le_sup (f := n) (Finset.mem_range.mpr hi)

/-- Potential positions are numbered once. Hubs are always present and
the remaining positions may be retained or omitted depending on the input. -/
structure Slots where
  keep : OrderCode → ℕ → Prop
  finite : ∀ i, FiniteUse fun J => keep J i
  hub : ℕ → ℕ
  increasing : StrictMono hub
  present : ∀ J i, keep J (hub i)

namespace Slots

variable (S : Slots)

theorem infinite (J : OrderCode) : (Set.ofPred (S.keep J)).Infinite := by
  apply (Set.infinite_range_of_injective S.increasing.injective).mono
  rintro _ ⟨i, rfl⟩
  exact S.present J i

/-- Old slot of the vertex numbered n in the output. -/
noncomputable def slot (J : OrderCode) : ℕ → ℕ := Nat.nth (S.keep J)

theorem strictMono_slot (J : OrderCode) : StrictMono (S.slot J) :=
  Nat.nth_strictMono (S.infinite J)

theorem range_slot (J : OrderCode) : Set.range (S.slot J) = Set.ofPred (S.keep J) :=
  Nat.range_nth_of_infinite (S.infinite J)

theorem kept (J : OrderCode) (n : ℕ) : S.keep J (S.slot J n) :=
  Nat.nth_mem_of_infinite (S.infinite J) n

open Classical in
/-- New number of a retained slot, counting earlier retained positions. -/
noncomputable def rank (J : OrderCode) : ℕ → ℕ := Nat.count (S.keep J)

theorem slot_rank (J : OrderCode) {i : ℕ} (h : S.keep J i) :
    S.slot J (S.rank J i) = i := by
  classical
  exact Nat.nth_count h

theorem rank_slot (J : OrderCode) (n : ℕ) : S.rank J (S.slot J n) = n := by
  classical
  exact Nat.count_nth_of_infinite (S.infinite J) n

noncomputable def renumber (J : OrderCode) : ℕ ≃ {i // S.keep J i} where
  toFun n := ⟨_, S.kept J n⟩
  invFun i := S.rank J i.val
  left_inv := S.rank_slot J
  right_inv i := Subtype.ext (S.slot_rank J i.property)

theorem rank_eq_of_agree (J K : OrderCode) (i : ℕ)
    (h : ∀ j < i, S.keep K j = S.keep J j) : S.rank K i = S.rank J i := by
  classical
  exact le_antisymm (Nat.count_mono_left fun j hj => (h j hj).mp)
    (Nat.count_mono_left fun j hj => (h j hj).mpr)

theorem finite_rank (i : ℕ) : FiniteUse fun J => S.rank J i := by
  intro J
  obtain ⟨n, hn⟩ := finite_prefix S.finite J i
  exact ⟨n, fun K h => S.rank_eq_of_agree J K i (hn K h)⟩

theorem finite_slot (i : ℕ) : FiniteUse fun J => S.slot J i := by
  intro J
  obtain ⟨n, hn⟩ := finite_prefix S.finite J (S.slot J i + 1)
  refine ⟨n, fun K h => ?_⟩
  have hk := (hn K h _ (Nat.lt_succ_self _)).mpr (S.kept J i)
  have e := S.rank_eq_of_agree J K (S.slot J i) fun j hj => hn K h j (Nat.lt_succ_of_lt hj)
  rw [S.rank_slot] at e
  exact (congrArg (S.slot K) e.symm).trans (S.slot_rank K hk)

theorem continuous_slot : Continuous S.slot :=
  continuous_pi fun i => (S.finite_slot i).continuous

theorem continuous_rank : Continuous S.rank :=
  continuous_pi fun i => (S.finite_rank i).continuous

/-- Pull adjacency on potential slots back to an adjacency table on ℕ. -/
noncomputable def graph (edge : OrderCode → Graph) (J : OrderCode) : Graph :=
  fun i j => edge J (S.slot J i) (S.slot J j)

theorem finite_graph {edge : OrderCode → Graph}
    (he : ∀ a b, FiniteUse fun J => edge J a b) (i j : ℕ) :
    FiniteUse fun J => S.graph edge J i j :=
  (S.finite_slot i).bind (g := fun a J => edge J a (S.slot J j)) fun a =>
    (S.finite_slot j).bind (g := fun b J => edge J a b) (he a)

theorem continuous_graph {edge : OrderCode → Graph}
    (he : ∀ a b, FiniteUse fun J => edge J a b) : Continuous (S.graph edge) :=
  continuous_pi fun i => continuous_pi fun j => (S.finite_graph he i j).continuous

noncomputable def hubIndex (J : OrderCode) (i : ℕ) := S.rank J (S.hub i)

@[simp] theorem slot_hubIndex (J : OrderCode) (i : ℕ) :
    S.slot J (S.hubIndex J i) = S.hub i :=
  S.slot_rank J (S.present J i)

theorem strictMono_hubIndex (J : OrderCode) : StrictMono (S.hubIndex J) := by
  intro i j h
  apply (S.strictMono_slot J).lt_iff_lt.mp
  rw [slot_hubIndex, slot_hubIndex]
  exact S.increasing h

/-- A test such as degree at least three can recover hub labels by enumeration.
It need only be correct on the presented graphs. -/
theorem nth_hub (J : OrderCode) (p : ℕ → Prop)
    (hp : ∀ n, p n ↔ S.slot J n ∈ Set.range S.hub) :
    Nat.nth p = S.hubIndex J := by
  have hr : Set.ofPred p = Set.range (S.hubIndex J) := by
    ext n
    change p n ↔ _
    rw [hp]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, (S.strictMono_slot J).injective ((S.slot_hubIndex J i).trans hi)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, (S.slot_hubIndex J i).symm⟩
  have inf : (Set.ofPred p).Infinite :=
    hr.symm ▸ Set.infinite_range_of_injective (S.strictMono_hubIndex J).injective
  exact ((Nat.nth_strictMono inf).range_inj_of_wellFoundedLT (S.strictMono_hubIndex J)).mp
    ((Nat.range_nth_of_infinite inf).trans hr)

/-- Read a comparison by testing the link between its two designated hubs.
Neither test needs continuity off the image. -/
theorem embeds_of_hub_tests {edge : OrderCode → Graph}
    (he : ∀ a b, FiniteUse fun J => edge J a b)
    (isHub : Graph → ℕ → Prop)
    (hubs : ∀ J n, isHub (S.graph edge J) n ↔ S.slot J n ∈ Set.range S.hub)
    (pair : ℕ × ℕ → ℕ × ℕ) (red : Graph → ℕ → ℕ → Bool)
    (marker : ∀ J p, red (S.graph edge J) (S.hubIndex J (pair p).1)
      (S.hubIndex J (pair p).2) = J.val p) :
    Embeds (S.graph edge) := by
  apply embeds_of_tests _ (S.finite_graph he) (fun g p =>
    red g (Nat.nth (isHub g) (pair p).1) (Nat.nth (isHub g) (pair p).2))
  intro J
  funext p
  rw [S.nth_hub J _ (hubs J)]
  exact marker J p

end Slots

/-- For a < b, length J a b gives the link length in edges. Values below
two mean no link. The other half of the table is ignored. -/
structure Links where
  length : OrderCode → ℕ → ℕ → ℕ
  finite : ∀ a b, FiniteUse fun J => length J a b

namespace Links

/-- The first interior position has index zero. -/
def interior (a b k : ℕ) := 2 * Nat.pair (Nat.pair a b) k + 1

def ends (s : ℕ) := Nat.unpair (Nat.unpair (s / 2)).1
def index (s : ℕ) := (Nat.unpair (s / 2)).2

@[simp] theorem ends_interior (a b k : ℕ) : ends (interior a b k) = (a,b) := by
  simp [ends, interior, Nat.mul_add_div]

@[simp] theorem index_interior (a b k : ℕ) : index (interior a b k) = k := by
  simp [index, interior, Nat.mul_add_div]

theorem interior_of_odd {s : ℕ} (h : s % 2 = 1) :
    interior (ends s).1 (ends s).2 (index s) = s := by
  unfold interior ends index
  rw [Nat.pair_unpair, Nat.pair_unpair]
  omega

variable (L : Links)

def size (J : OrderCode) (s : ℕ) := L.length J (ends s).1 (ends s).2

def slots : Slots where
  keep J s := s % 2 = 0 ∨ ((ends s).1 < (ends s).2 ∧ index s + 2 ≤ L.size J s)
  finite s J := by
    obtain ⟨n, hn⟩ := L.finite (ends s).1 (ends s).2 J
    refine ⟨n, fun K h => ?_⟩
    simp only [size, hn K h]
  hub i := 2 * i
  increasing := by
    intro i j h
    exact Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2)
  present J i := Or.inl (by omega)

@[simp] theorem keep_interior (J : OrderCode) (a b k : ℕ) :
    L.slots.keep J (interior a b k) ↔ a < b ∧ k + 2 ≤ L.length J a b := by
  have odd : interior a b k % 2 = 1 := by unfold interior; omega
  simp [slots, size, odd]

theorem slot_cases (J : OrderCode) (n : ℕ) :
    (∃ i, L.slots.slot J n = 2 * i) ∨
    ∃ a b k, a < b ∧ k + 2 ≤ L.length J a b ∧ L.slots.slot J n = interior a b k := by
  let s := L.slots.slot J n
  by_cases h : s % 2 = 0
  · exact Or.inl ⟨s / 2, show s = 2 * (s / 2) by omega⟩
  have e := interior_of_odd (s := s) (by omega)
  have hk : L.slots.keep J s := L.slots.kept J n
  have valid := (L.keep_interior J (ends s).1 (ends s).2 (index s)).mp (e.symm ▸ hk)
  exact Or.inr ⟨_, _, _, valid.1, valid.2, e.symm⟩

/-- From a retained interior position, join the left hub at the start,
and either the next position or the right hub. Only retained slots are queried. -/
def step (s t len : ℕ) : Bool :=
  decide (s % 2 = 1 ∧ ((index s = 0 ∧ t = 2 * (ends s).1) ∨
    (index s + 2 = len ∧ t = 2 * (ends s).2) ∨
    (index s + 2 < len ∧ t = interior (ends s).1 (ends s).2 (index s + 1))))

def edge (J : OrderCode) (s t : ℕ) : Bool :=
  s != t && (step s t (L.size J s) || step t s (L.size J t))

theorem finite_edge (s t : ℕ) : FiniteUse fun J => L.edge J s t := by
  intro J
  obtain ⟨m, hm⟩ := L.finite (ends s).1 (ends s).2 J
  obtain ⟨n, hn⟩ := L.finite (ends t).1 (ends t).2 J
  refine ⟨max m n, fun K h => ?_⟩
  simp only [edge, size, hm K (h.mono (le_max_left ..)), hn K (h.mono (le_max_right ..))]

noncomputable def graph := L.slots.graph L.edge

theorem symmetric (J : OrderCode) (i j : ℕ) : L.graph J i j = L.graph J j i := by
  simp only [graph, Slots.graph, edge, bne_comm, Bool.or_comm]

@[simp] theorem loopless (J : OrderCode) (i : ℕ) : L.graph J i i = false := by
  simp [graph, Slots.graph, edge]

theorem continuous_graph : Continuous L.graph := L.slots.continuous_graph L.finite_edge

theorem embeds (isHub : Graph → ℕ → Prop)
    (hubs : ∀ J n, isHub (L.graph J) n ↔ ∃ i, 2 * i = L.slots.slot J n)
    (pair : ℕ × ℕ → ℕ × ℕ) (red : Graph → ℕ → ℕ → Bool)
    (marker : ∀ J p, red (L.graph J) (L.slots.hubIndex J (pair p).1)
      (L.slots.hubIndex J (pair p).2) = J.val p) :
    Embeds L.graph :=
  L.slots.embeds_of_hub_tests L.finite_edge isHub hubs pair red marker

end Links

end VCSimpler.FO.OrderCoding
