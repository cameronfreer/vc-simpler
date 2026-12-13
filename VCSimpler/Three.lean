module

public import VCSimpler.StableGeneric

/-! # Three points and the absolute size bound -/

@[expose] public section

namespace VCSimpler

/-- Among three pair covers, one contains the third point. No choice of
least closures, and no compatibility between the three choices, is needed. -/
theorem Tables.three {α : Type} [DecidableEq α] [Fintype α] (p : Tables α)
    {i j k : α} {X Y Z : Finset α}
    (cx : p.closed X) (cy : p.closed Y) (cz : p.closed Z)
    (ix : i ∈ X) (jx : j ∈ X) (jy : j ∈ Y) (ky : k ∈ Y) (kz : k ∈ Z) (iz : i ∈ Z) :
    k ∈ X ∨ i ∈ Y ∨ j ∈ Z := by
  by_contra! h
  suffices go : ∀ U, p.closed U → i ∈ U → j ∈ U → k ∈ U → False from
    go _ p.univ_closed (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro cl hi hj hk
    have big : 1 < U.card := Finset.one_lt_card.mpr ⟨i,hi,j,hj,by grind⟩
    obtain ⟨C,D,lc,ld,c,d,_,sc,sd,cover⟩ := p.binary cl big
    have left := ih C ⟨lc,fun sub => by have := Finset.card_le_card sub; omega⟩ c
    have right := ih D ⟨ld,fun sub => by have := Finset.card_le_card sub; omega⟩ d
    have split (V) (cv : p.closed V) (bad : ¬ U ⊆ V) :=
      cover (U ∩ V) (p.inter_closed cl cv)
        ⟨Finset.inter_subset_left,fun h => bad (h.trans Finset.inter_subset_right)⟩
    have x := split X cx (fun s => h.1 (s hk))
    have y := split Y cy (fun s => h.2.1 (s hi))
    have z := split Z cz (fun s => h.2.2 (s hj))
    grind

namespace Reading

open Set Cardinal Context

universe u
variable {M : Type u} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

theorem Lawful.three (law : Lawful ξ l) (X Y Z : Context ξ l) {x y z : M}
    (xx : x ∈ range X.point) (yx : y ∈ range X.point)
    (yy : y ∈ range Y.point) (zy : z ∈ range Y.point)
    (zz : z ∈ range Z.point) (xz : x ∈ range Z.point) :
    z ∈ range X.point ∨ x ∈ range Y.point ∨ y ∈ range Z.point := by
  obtain ⟨U,hu⟩ := exists_cover law ![x,y,z]
  obtain ⟨i,hi⟩ := hu (mem_range_self 0)
  obtain ⟨j,hj⟩ := hu (mem_range_self 1)
  obtain ⟨k,hk⟩ := hu (mem_range_self 2)
  change U.point i = x at hi
  change U.point j = y at hj
  change U.point k = z at hk
  subst x y z
  simpa only [mem_indices] using U.chart.tables.three (inter_closed law U X)
    (inter_closed law U Y) (inter_closed law U Z) (mem_indices.mpr xx) (mem_indices.mpr yx)
    (mem_indices.mpr yy) (mem_indices.mpr zy) (mem_indices.mpr zz) (mem_indices.mpr xz)

/-- A countable set of reference points makes countable comparison sets.
Any uncountable set is then cofinal. -/
theorem Lawful.card_le (law : Lawful ξ l) : #M ≤ ℵ₁ := by
  classical
  let := law.infinite
  have pair (x y : M) : ∃ C : Context ξ l, x ∈ range C.point ∧ y ∈ range C.point := by
    obtain ⟨C,h⟩ := exists_cover law ![x,y]
    exact ⟨C,h (mem_range_self 0),h (mem_range_self 1)⟩
  choose C first second using pair
  let b := Infinite.natEmbedding M
  let S (x : M) := ⋃ i : ℕ, range (C x (b i)).point
  have count (x) : (S x).Countable := countable_iUnion fun i => (finite_range _).countable
  have total (x y : M) : x ∈ S y ∨ y ∈ S x := by
    obtain ⟨z,⟨i,rfl⟩,out⟩ := (Set.infinite_range_of_injective b.injective).exists_notMem_finite
      (finite_range (C x y).point)
    have h := law.three (C x y) (C y (b i)) (C x (b i)) (first ..) (second ..)
      (first ..) (second ..) (second ..) (first ..)
    exact (h.resolve_left out).imp (mem_iUnion_of_mem i) (mem_iUnion_of_mem i)
  by_contra! lt
  let I := (ℵ₁ : Cardinal.{u}).out
  have size : #I = ℵ₁ := mk_out _
  obtain ⟨e⟩ := (show Nonempty (I ↪ M) from (size.trans_le lt.le : #I ≤ #M))
  have all : (⋃ i, S (e i)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_contra h
    have sub : range e ⊆ S x := by
      rintro _ ⟨i,rfl⟩
      exact (total x (e i)).resolve_left (fun hx => h (mem_iUnion_of_mem i hx))
    have small := le_aleph0_iff_set_countable.mpr ((count x).mono sub)
    rw [mk_range_eq e e.injective,size] at small
    exact aleph0_lt_aleph_one.not_ge small
  have h := mk_iUnion_le (fun i => S (e i))
  rw [all,mk_univ,size] at h
  exact lt.not_ge (h.trans ((mul_le_mul' le_rfl (ciSup_le' fun i =>
    (le_aleph0_iff_set_countable.mpr (count (e i))).trans aleph0_lt_aleph_one.le)).trans_eq
      (mul_eq_self aleph0_lt_aleph_one.le)))

open Ordinal

/-- Every block is used. This works without countability of the carrier. -/
theorem Receiver.card_ge (r : Receiver ξ l) : Cardinal.lift.{u} ξ.card ≤ #M := by
  have hit (i : Set.Iio ξ) : ∃ x, l x = some (i.val,1) := by
    obtain ⟨x,hx⟩ := successor_departs
      (receiver_project r (Order.succ_le_of_lt i.property)) 1
    exact ⟨x,Stamp.eq_of_project_some hx⟩
  choose pt stamp using hit
  have inj : Function.Injective pt := fun i j h => Subtype.ext
    (congrArg Prod.fst (Option.some.inj ((stamp i).symm.trans ((congrArg l h).trans (stamp j)))))
  have e := (Ordinal.ToType.mk (o := ξ)).toEquiv.symm.injective
  simpa using Cardinal.lift_mk_le_lift_mk_of_injective (inj.comp e)

theorem Reaches.card_eq (r : Reaches M ω₁) : #M = ℵ₁ := by
  obtain ⟨l,h⟩ := r
  exact le_antisymm h.1.card_le (by simpa using h.card_ge)

theorem misses_second : ¬ Reaches M (ω_ 2) := by
  rintro ⟨l,h⟩
  have le := h.card_ge.trans h.1.card_le
  simp at le

theorem Reaches.last_any (base : Reaches M 0) :
    ∃ ρ < ω_ 2, Reaches M ρ ∧ ¬ Reaches M (Order.succ ρ) := by
  by_contra! next
  exact misses_second (base.to_cut next)

theorem _root_.VCSimpler.Scott.process_lt_second (base : Reaches M 0) :
    Scott.processRank M < Ordinal.lift.{u} (ω_ (2 : Ordinal.{0})) :=
  lt_of_not_ge fun ge => misses_second ((Scott.rank_ge_cut_iff
    (fun _ lt => isPrincipal_add_omega 2 lt
      (omega0_lt_omega_one.trans (omega_lt_omega.mpr one_lt_two))) base).mp ge)

end Reading
end VCSimpler
