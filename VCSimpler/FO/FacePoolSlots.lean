module

public import VCSimpler.FO.FacePoolQuota

/-! # Nested reservations on the common factorial slot set

Number the private pieces first. A case receives all slots owned by it or by
one of its descendants. This reserves for all patterns at once and never
requires renumbering the positions when a new support is processed.
-/

@[expose] public section

namespace VCSimpler.FO.FacePool

open Finset
open scoped Classical

abbrev Slot (n : ℕ) := Fin (Supports.N n)

namespace Plan

variable {ι : Type*} (P : Plan ι)

/-- `Under a x` means the pool for `x` is nested under `a`, allowing equality. -/
inductive Under (a : ι) : ι → Prop
  | refl : Under a a
  | step {x y} : P.parent x = some y → Under a y → Under a x

namespace Under

variable {P} {a b x : ι}

theorem trans (hab : P.Under a b) (hbx : P.Under b x) : P.Under a x := by
  induction hbx with
  | refl => exact hab
  | step hp _ ih => exact step hp ih

theorem monotone {m : ι → ℕ} (h : P.Under a x)
    (hm : ∀ {i j}, P.parent j = some i → m i < m j) : m a ≤ m x := by
  induction h with
  | refl => exact le_rfl
  | step hp _ ih => exact ih.trans (hm hp).le

theorem strict {m : ι → ℕ} (h : P.Under a x) (hne : a ≠ x)
    (hm : ∀ {i j}, P.parent j = some i → m i < m j) : m a < m x := by
  cases h with
  | refl => exact False.elim (hne rfl)
  | step hp hy => exact (hy.monotone hm).trans_lt (hm hp)

theorem eq_of_root (h : P.Under a x) (hx : P.parent x = none) : a = x := by
  cases h with
  | refl => rfl
  | step hp _ => simp [hx] at hp

theorem size_le (h : P.Under a x) : P.size a ≤ P.size x :=
  h.monotone P.grows

theorem comparable (ha : P.Under a x) (hb : P.Under b x) :
    P.Under a b ∨ P.Under b a := by
  induction ha with
  | refl => exact Or.inr hb
  | step hp hy ih =>
    cases hb with
    | refl => exact Or.inl (step hp hy)
    | step hq hz =>
      cases Option.some.inj (hp.symm.trans hq)
      exact ih hz

theorem eq_of_parent (h : P.Under a b) (hp : P.parent a = P.parent b) : a = b := by
  cases h with
  | refl => rfl
  | step hq hy => exact False.elim ((P.grows (hp.trans hq)).not_ge hy.size_le)

theorem eq_or_child (h : P.Under a x) :
    a = x ∨ ∃ c, P.parent c = some a ∧ P.Under c x := by
  induction h with
  | refl => exact Or.inl rfl
  | step hp _ ih =>
    right
    rcases ih with rfl | ⟨c, hc, h⟩
    · exact ⟨_, hp, refl⟩
    · exact ⟨c, hc, step hp h⟩

end Under

variable [Fintype ι] {n : ℕ} (hn : P.threshold ≤ n)

/-- All private pieces, with no padding or leftovers. -/
noncomputable def numbering : (Σ i, Fin (P.free n i)) ≃ Slot n :=
  Fintype.equivFinOfCardEq (by simp only [Fintype.card_sigma, Fintype.card_fin, P.sum_free hn])

/-- The deepest case to reserve this position across all patterns. -/
noncomputable def owner (v : Slot n) := ((P.numbering hn).symm v).1

noncomputable def piece (a : ι) : Finset (Slot n) := univ.filter fun v => P.owner hn v = a

noncomputable def pool (a : ι) : Finset (Slot n) :=
  univ.filter fun v => P.Under a (P.owner hn v)

/-- The part of a pool used by children, including all deeper reservations. -/
noncomputable def reserved (a : ι) := (P.children a).biUnion (P.pool hn)

/-- Positions counted for the given case, including every larger case in its cone. -/
noncomputable def missing (a : ι) := (P.cone a).biUnion (P.pool hn)

variable {a b : ι} {v : Slot n}

@[simp] theorem mem_piece : v ∈ P.piece hn a ↔ P.owner hn v = a :=
  mem_filter.trans (and_iff_right (mem_univ _))

@[simp] theorem mem_pool : v ∈ P.pool hn a ↔ P.Under a (P.owner hn v) :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem mem_missing : v ∈ P.missing hn a ↔ ∃ b ∈ P.cone a, v ∈ P.pool hn b :=
  mem_biUnion

theorem card_piece (a : ι) : (P.piece hn a).card = P.free n a := by
  suffices (univ : Finset (Fin (P.free n a))).card = (P.piece hn a).card by
    simpa using this.symm
  refine card_bij (fun i _ => P.numbering hn ⟨a, i⟩) ?_ ?_ ?_
  · intro i _
    simp [owner]
  · intro i _ j _ hij
    exact eq_of_heq (Sigma.mk.inj ((P.numbering hn).injective hij)).2
  · intro v hv
    obtain ⟨⟨x, i⟩, rfl⟩ := (P.numbering hn).surjective v
    simp [owner] at hv
    subst x
    exact ⟨i, mem_univ _, rfl⟩

theorem pool_subset (h : P.Under a b) : P.pool hn b ⊆ P.pool hn a := by
  intro v hv
  exact (P.mem_pool hn).mpr (h.trans ((P.mem_pool hn).mp hv))

theorem child_subset (h : P.parent b = some a) : P.pool hn b ⊆ P.pool hn a :=
  P.pool_subset hn (.step h .refl)

theorem disjoint_of_incomparable (hab : ¬ P.Under a b) (hba : ¬ P.Under b a) :
    Disjoint (P.pool hn a) (P.pool hn b) := by
  refine disjoint_left.mpr fun v hv hw => ?_
  exact (((P.mem_pool hn).mp hv).comparable ((P.mem_pool hn).mp hw)).elim hab hba

theorem siblings (hp : P.parent a = P.parent b) (hne : a ≠ b) :
    Disjoint (P.pool hn a) (P.pool hn b) :=
  P.disjoint_of_incomparable hn (fun h => hne (h.eq_of_parent hp))
    (fun h => hne (h.eq_of_parent hp.symm).symm)

theorem children_disjoint (a : ι) :
    (P.children a : Set ι).PairwiseDisjoint (P.pool hn) :=
  fun _ hi _ hj hne =>
    P.siblings hn ((P.mem_children.mp hi).trans (P.mem_children.mp hj).symm) hne

theorem roots_disjoint :
    (P.cone P.base : Set ι).PairwiseDisjoint (P.pool hn) :=
  fun i hi j hj hne => P.siblings hn (((P.roots i).mp hi).trans ((P.roots j).mp hj).symm) hne

theorem split (a : ι) : P.pool hn a = P.piece hn a ∪ P.reserved hn a := by
  ext v
  rw [mem_pool, mem_union, mem_piece, reserved, mem_biUnion]
  constructor
  · intro h
    rcases h.eq_or_child with e | ⟨c, hc, hcv⟩
    · exact Or.inl e.symm
    · exact Or.inr ⟨c, P.mem_children.mpr hc, (P.mem_pool hn).mpr hcv⟩
  · rintro (h | ⟨c, hc, hcv⟩)
    · rw [h]
      exact .refl
    · exact (P.mem_pool hn).mp (P.child_subset hn (P.mem_children.mp hc) hcv)

theorem piece_disjoint (a : ι) : Disjoint (P.piece hn a) (P.reserved hn a) := by
  refine disjoint_left.mpr fun v hv hw => ?_
  obtain ⟨c, hc, hcv⟩ := mem_biUnion.mp hw
  have h := (P.mem_pool hn).mp hcv
  rw [(P.mem_piece hn).mp hv] at h
  exact (P.grows (P.mem_children.mp hc)).not_ge h.size_le

theorem card_pool (a : ι) : (P.pool hn a).card = P.b n a := by
  refine P.descending (C := fun i => (P.pool hn i).card = P.b n i) ?_ a
  intro i ih
  rw [P.split hn, card_union_of_disjoint (P.piece_disjoint hn i), P.card_piece hn,
    reserved, card_biUnion (P.children_disjoint hn i), ← P.free_add_children hn i]
  exact congrArg (_ + ·) (sum_congr rfl fun d hd => ih d (P.grows (P.mem_children.mp hd)))

theorem card_reserved (a : ι) :
    (P.reserved hn a).card = ∑ c ∈ P.children a, P.b n c := by
  rw [reserved, card_biUnion (P.children_disjoint hn a)]
  exact sum_congr rfl fun c _ => P.card_pool hn c

theorem less_than_half (a : ι) : 2 * (P.reserved hn a).card < (P.pool hn a).card := by
  rw [P.card_reserved hn, P.card_pool hn]
  exact P.children_small hn a

theorem card_missing (a : ι) (h : (P.cone a : Set ι).PairwiseDisjoint (P.pool hn)) :
    (P.missing hn a).card = q n (P.size a) := by
  rw [missing, card_biUnion h, ← P.sum_cone hn a]
  exact sum_congr rfl fun d _ => P.card_pool hn d

theorem roots_cover : P.missing hn P.base = univ := by
  apply eq_univ_of_card
  rw [P.card_missing hn P.base (P.roots_disjoint hn), P.zero, q_zero, Fintype.card_fin]

/-- One distinguished, unreserved position for each case. -/
noncomputable def pin (a : ι) := P.numbering hn ⟨a, ⟨0, P.free_pos hn a⟩⟩

@[simp] theorem owner_pin (a : ι) : P.owner hn (P.pin hn a) = a := by
  simp [owner, pin]

theorem pin_injective : Function.Injective (P.pin hn) :=
  Function.LeftInverse.injective (P.owner_pin hn)

@[simp] theorem pin_mem_pool : P.pin hn a ∈ P.pool hn b ↔ P.Under b a := by
  rw [P.mem_pool hn, P.owner_pin hn]

theorem pin_free (a : ι) : P.pin hn a ∈ P.pool hn a \ P.reserved hn a :=
  mem_sdiff.mpr ⟨(P.pin_mem_pool hn).mpr .refl, disjoint_left.mp (P.piece_disjoint hn a)
    ((P.mem_piece hn).mpr (P.owner_pin hn a))⟩

theorem root_pin_mem_missing (hb : P.parent b = none) :
    P.pin hn b ∈ P.missing hn a ↔ b ∈ P.cone a := by
  rw [P.mem_missing hn]
  constructor
  · rintro ⟨c, hc, hv⟩
    rwa [← ((P.pin_mem_pool hn).mp hv).eq_of_root hb]
  · exact fun h => ⟨b, h, (P.pin_mem_pool hn).mpr .refl⟩

theorem pool_subset_iff : P.pool hn b ⊆ P.pool hn a ↔ P.Under a b :=
  ⟨fun h => (P.pin_mem_pool hn).mp (h ((P.pin_mem_pool hn).mpr .refl)), P.pool_subset hn⟩

end Plan

end VCSimpler.FO.FacePool
