module

public import VCSimpler.FO.OrderCoding

/-! # Recovering order markers from the numbered subdivision

The raw numbering in OrderCoding puts exactly one potential interior slot
between consecutive hubs. In the increasing presentation the gap records
whether that slot survived. We recover the hubs themselves by unbounded
adjacency, using only a supply of links to later hubs.
-/

@[expose] public section

namespace VCSimpler.FO.MarkerInjection

open OrderCoding OrderCoding.Links

/-- Each hub has arbitrarily late partners. Only the upper triangle matters. -/
def Rich (L : Links) : Prop :=
  ∀ J a N, ∃ b, a < b ∧ N < b ∧ 2 ≤ L.length J a b

def InfiniteNeighbors (g : Graph) (i : ℕ) : Prop :=
  ∀ N, ∃ j > N, g i j = true

variable (L : Links)

private theorem odd_interior (a b k : ℕ) : interior a b k % 2 = 1 := by
  unfold Links.interior
  omega

private theorem first_edge (J : OrderCode) (a b : ℕ) :
    L.edge J (2 * a) (interior a b 0) = true := by
  have ne : 2 * a ≠ interior a b 0 := by have := odd_interior a b 0; omega
  simp [edge, step, odd_interior, ne]

theorem hub_infinite (hL : Rich L) (J : OrderCode) (a : ℕ) :
    InfiniteNeighbors (L.graph J) (L.slots.hubIndex J a) := by
  intro N
  obtain ⟨b, ab, hb, len⟩ := hL J a (L.slots.slot J N)
  have kept := (L.keep_interior J a b 0).mpr ⟨ab, len⟩
  refine ⟨L.slots.rank J (interior a b 0), ?_, ?_⟩
  · apply (L.slots.strictMono_slot J).lt_iff_lt.mp
    rw [L.slots.slot_rank J kept]
    have h := (Nat.right_le_pair a b).trans (Nat.left_le_pair (Nat.pair a b) 0)
    unfold Links.interior
    omega
  · unfold Links.graph Slots.graph
    rw [Slots.slot_hubIndex, L.slots.slot_rank J kept]
    exact first_edge L J a b

/-- A step arriving at an odd slot can only come from the preceding
interior on that same link. Its raw index is strictly smaller. -/
private theorem incoming {s t len : ℕ} (odd : s % 2 = 1) (h : step t s len = true) :
    t < s := by
  simp only [step, decide_eq_true_eq] at h
  rcases h with ⟨ht, ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩⟩
  · omega
  · omega
  · have inc : interior (ends t).1 (ends t).2 (index t) <
        interior (ends t).1 (ends t).2 (index t + 1) := by
      unfold Links.interior
      have := Nat.pair_lt_pair_right (Nat.pair (ends t).1 (ends t).2)
        (show index t < index t + 1 by omega)
      omega
    rwa [interior_of_odd ht, ← e] at inc

def bound (s : ℕ) :=
  s + 2 * (ends s).1 + 2 * (ends s).2 + interior (ends s).1 (ends s).2 (index s + 1)

theorem odd_edge_bound (J : OrderCode) {s t : ℕ} (odd : s % 2 = 1)
    (h : L.edge J s t = true) : t ≤ bound s := by
  simp only [edge, Bool.and_eq_true, Bool.or_eq_true] at h
  unfold bound
  rcases h.2 with h | h
  · simp only [step, decide_eq_true_eq] at h
    rcases h.2 with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> omega
  · have := incoming odd h
    omega

theorem infiniteNeighbors_iff (hL : Rich L) (J : OrderCode) (i : ℕ) :
    InfiniteNeighbors (L.graph J) i ↔ L.slots.slot J i ∈ Set.range L.slots.hub := by
  constructor
  · intro h
    rcases L.slot_cases J i with ⟨a, ha⟩ | ⟨a, b, k, _, _, e⟩
    · exact ⟨a, ha.symm⟩
    obtain ⟨j, hj, edge⟩ := h (bound (L.slots.slot J i))
    have odd : L.slots.slot J i % 2 = 1 := e.symm ▸ odd_interior a b k
    exact False.elim (hj.not_ge (((L.slots.strictMono_slot J).id_le j).trans
      (odd_edge_bound L J odd (t := L.slots.slot J j) edge)))
  · rintro ⟨a, ha⟩
    have e := (L.slots.strictMono_slot J).injective ((L.slots.slot_hubIndex J a).trans ha)
    exact e ▸ hub_infinite L hL J a

theorem recover_hubs (hL : Rich L) (J : OrderCode) :
    Nat.nth (InfiniteNeighbors (L.graph J)) = L.slots.hubIndex J :=
  L.slots.nth_hub J _ (infiniteNeighbors_iff L hL J)

/-- A graph-only test for a gap at the raw odd slot s. -/
def Gap (g : Graph) (s : ℕ) : Prop :=
  let hub := Nat.nth (InfiniteNeighbors g)
  hub (s / 2) + 1 < hub (s / 2 + 1)

private theorem slot_hub (J : OrderCode) (a : ℕ) :
    L.slots.slot J (L.slots.hubIndex J a) = 2 * a :=
  L.slots.slot_hubIndex J a

theorem gap_iff_keep (hL : Rich L) (J : OrderCode) {s : ℕ} (odd : s % 2 = 1) :
    Gap (L.graph J) s ↔ L.slots.keep J s := by
  unfold Gap
  rw [recover_hubs L hL J]
  let a := s / 2
  change L.slots.hubIndex J a + 1 < L.slots.hubIndex J (a + 1) ↔ _
  have lo : 2 * a < s := by unfold a; omega
  have hi : s < 2 * (a + 1) := by unfold a; omega
  have inc := L.slots.strictMono_slot J
  constructor
  · intro h
    have left := inc (show L.slots.hubIndex J a < L.slots.hubIndex J a + 1 by omega)
    have right := inc h
    rw [slot_hub] at left right
    have e : L.slots.slot J (L.slots.hubIndex J a + 1) = s := by omega
    exact e ▸ L.slots.kept J _
  · intro h
    have left : L.slots.hubIndex J a < L.slots.rank J s := by
      rw [← inc.lt_iff_lt, slot_hub, L.slots.slot_rank J h]
      exact lo
    have right : L.slots.rank J s < L.slots.hubIndex J (a + 1) := by
      rw [← inc.lt_iff_lt, slot_hub, L.slots.slot_rank J h]
      exact hi
    exact lt_of_le_of_lt left right

theorem gap_interior_iff (hL : Rich L) (J : OrderCode) (a b k : ℕ) :
    Gap (L.graph J) (interior a b k) ↔ a < b ∧ k + 2 ≤ L.length J a b :=
  (gap_iff_keep L hL J (odd_interior a b k)).trans (L.keep_interior J a b k)

/-- The first missing position, plus one, gives the length of a present link.
The value zero represents absence, including any table entry below two. -/
noncomputable def readLength (g : Graph) (a b : ℕ) : ℕ := by
  classical
  exact if Gap g (interior a b 0) then
    sInf {k : ℕ | ¬ Gap g (interior a b k)} + 1 else 0

theorem readLength_graph (hL : Rich L) (J : OrderCode) (a b : ℕ) :
    readLength (L.graph J) a b =
      if a < b ∧ 2 ≤ L.length J a b then L.length J a b else 0 := by
  classical
  unfold readLength
  by_cases h : a < b ∧ 2 ≤ L.length J a b
  · rw [ite_eq_left h, ite_eq_left ((gap_interior_iff L hL J a b 0).mpr h)]
    have least : IsLeast {k : ℕ | ¬ Gap (L.graph J) (interior a b k)}
        (L.length J a b - 1) := by
      constructor
      · simp only [Set.mem_ofPred_eq, gap_interior_iff L hL J]
        omega
      · intro k hk
        simp only [Set.mem_ofPred_eq, gap_interior_iff L hL J] at hk
        omega
    rw [least.csInf_eq]
    omega
  · rw [ite_eq_right h, ite_eq_right (mt (gap_interior_iff L hL J a b 0).mp h)]

/-- A marker only constrains the input length table. All recovery from
the graph, including the locations of the hubs, is proved above. -/
def Marked (base : ℕ) (ports : ℕ × ℕ → ℕ × ℕ) : Prop :=
  ∀ J p, (ports p).1 < (ports p).2 ∧
    L.length J (ports p).1 (ports p).2 = if J.val p then base + 4 else base + 2

noncomputable def decode (base : ℕ) (ports : ℕ × ℕ → ℕ × ℕ) (g : Graph) : Bits :=
  fun p => decide (readLength g (ports p).1 (ports p).2 = base + 4)

theorem decode_graph (hL : Rich L) {base : ℕ} {ports : ℕ × ℕ → ℕ × ℕ}
    (mark : Marked L base ports) (J : OrderCode) :
    decode base ports (L.graph J) = J.val := by
  funext p
  obtain ⟨lt, len⟩ := mark J p
  unfold decode
  rw [readLength_graph L hL, len]
  cases J.val p <;> simp [lt]

theorem embeds_of_markers (hL : Rich L) {base : ℕ} {ports : ℕ × ℕ → ℕ × ℕ}
    (mark : Marked L base ports) : Embeds L.graph :=
  embeds_of_tests L.graph (L.slots.finite_graph L.finite_edge)
    (decode base ports) (decode_graph L hL mark)

end VCSimpler.FO.MarkerInjection
