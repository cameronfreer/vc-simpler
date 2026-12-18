module

public import Mathlib.SetTheory.Cardinal.Continuum
public import VCSimpler.FO.AuxiliarySystem
import TauCeti.SetTheory.Cardinal.Partition.ErdosRado

/-! # Cardinal bounds for survivors and deletion rounds

At index `i` a light support carries at most `i + 1` edges. Above the
continuum, Erdős–Rado would put `i + 2` distinct survivors on such a
support for some `i`. Since a point can depart in only one round, the
same cardinal bound applies to the height of the system.
-/

@[expose] public section

namespace VCSimpler.FO

open Cardinal

universe u

/-- Choosing one departing point in each round embeds the rounds into the carrier. -/
theorem card_le_of_disjoint_departures {X : Type u} {ξ : Ordinal.{u}}
    (depart : Ordinal.{u} → Set X) (hit : ∀ β < ξ, (depart β).Nonempty)
    (disj : (Set.Iio ξ).PairwiseDisjoint depart) : ξ.card ≤ #X := by
  choose f hf using fun i : Set.Iio ξ => hit i i.property
  have inj : Function.Injective f := by
    intro i j eq
    exact Subtype.ext (disj.elim_set i.property j.property (f i) (hf i) (eq ▸ hf j))
  rw [← mk_toType]
  exact mk_le_of_injective (inj.comp Ordinal.ToType.mk.symm.injective)

/-- The bound holds for every active initial segment, even before a height is known. -/
theorem Unsigned.System.card_le_of_active {X : Type} [DecidableEq X] (s : Unsigned.System X)
    {ξ : Ordinal.{0}} (active : ∀ β < ξ, s.Active (s.remaining β)) : ξ.card ≤ #X := by
  apply card_le_of_disjoint_departures (fun β => {x | ∃ d, s.Departs β x d})
  · exact fun β lt => (s.active_iff β).mp (active β lt)
  · intro i _ j _ ne
    apply Set.disjoint_left.mpr
    rintro x ⟨d, hd⟩ ⟨e, he⟩
    exact ne (s.departs_unique hd he).1

/-- Every system stops, including systems on uncountable carriers. -/
theorem Unsigned.System.existsUnique_height {X : Type} [DecidableEq X] (s : Unsigned.System X) :
    ∃! ξ, s.IsHeight ξ := by
  have stop : ∃ ξ, ¬ s.Active (s.remaining ξ) := by
    by_contra! h
    have bound := s.card_le_of_active (ξ := (Order.succ #X).ord) (fun β _ => h β)
    rw [card_ord] at bound
    exact (Order.lt_succ _).not_ge bound
  obtain ⟨ξ, done, first⟩ := wellFounded_lt.has_min
    {ξ | ¬ s.Active (s.remaining ξ)} stop
  have active : ∀ β < ξ, s.Active (s.remaining β) :=
    fun β lt => by_contra fun bad => first β bad lt
  exact ⟨ξ, ⟨done, active⟩, fun η h =>
    le_antisymm (le_of_not_gt fun lt => done (h.2 _ lt))
      (le_of_not_gt fun lt => h.1 (active _ lt))⟩

namespace Auxiliary.Survival

/-- Color pairs by a level at which the relation holds on the whole pair.
Once the common color is known, take a finite subset larger than its edge bound. -/
private theorem exists_uniform_level {X : Type} (big : 𝔠 < #X) (R : ℕ → X → X → Prop)
    (levels : ∀ S : Finset X, ∃ i, ∀ a ∈ S, ∀ b ∈ S, R i a b) :
    ∃ (i : ℕ) (F : Finset X), F.card = i + 2 ∧ ∀ a ∈ F, ∀ b ∈ F, R i a b := by
  classical
  choose color good using fun s : Set.powersetCard X 2 => levels s.val
  have large : iteratedTwoPow ℵ₀ 1 < #X := by simpa using big
  have er : PartitionRel #X ℵ₀ 2 ℵ₀ :=
    (erdos_rado (κ := ℵ₀) le_rfl 1).mono (Order.succ_le_of_lt large) (Order.le_succ _) le_rfl
  obtain ⟨H, size, hom⟩ := partitionRel_iff_powersetCard.mp er X ℕ rfl mk_nat.le color
  have inf := aleph0_le_mk_set.mp size
  obtain ⟨T, sub, two⟩ := inf.exists_subset_card_eq 2
  let t : Set.powersetCard X 2 := ⟨T, two⟩
  obtain ⟨F, inside, card⟩ := inf.exists_subset_card_eq (color t + 2)
  refine ⟨color t, F, card, ?_⟩
  intro a ha b hb
  -- When a = b, extend the singleton to a pair inside F.
  have ab : ({a, b} : Finset X) ⊆ F :=
    Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  obtain ⟨S, incl, part, hS⟩ := Finset.exists_subsuperset_card_eq ab Finset.card_le_two
    (by omega)
  let s : Set.powersetCard X 2 := ⟨S, hS⟩
  rw [hom t s sub ((Finset.coe_subset.mpr part).trans inside)]
  exact good s a (incl (by simp)) b (incl (by simp))

open FirstOrder FirstOrder.Language
open Finset (mem_biUnion mem_image mem_image_of_mem subset_biUnion_of_mem)

variable {M : Type} [lang.Structure M] [DecidableEq M] {l : Laws M} {p : ℕ → M}

/-- A stable cover gives a common lightness test for the chosen representatives. -/
private theorem exists_light_level (cofinal : l.order.Cofinal) (F : Finset (Point l p)) :
    ∃ i, ∀ a ∈ F, ∀ b ∈ F, ∀ x ∈ a.out.edge i, ∀ y ∈ b.out.edge i,
      x ≠ y → Weight i x y (l.order.value 0) := by
  classical
  let r : Point l p → Run p := Quotient.out
  obtain ⟨W, _, mem, k, stable⟩ := cover_runs l cofinal (F.image r)
  obtain ⟨q⟩ := stable k le_rfl
  have sub (a) (ha : a ∈ F) : (r a).edge k ⊆ W k :=
    ((mem_edgesOn l.toLocalLaws).mp (mem _ (mem_image_of_mem r ha) k)).1
  exact ⟨k, fun a ha b hb x hx y hy =>
    (l.weights.light_iff_pairs l.order q.vert).mp q.light x (sub a ha hx) y (sub b hb hy)⟩

/-- At any level, meeting would identify the two quotient points. -/
private theorem out_edge_injective (i : ℕ) :
    Function.Injective (fun a : Point l p => a.out.edge i) := by
  intro a b eq
  exact (Quotient.out_eq a).symm.trans
    ((Quotient.sound (show a.out.meet b.out from ⟨i, eq⟩)).trans (Quotient.out_eq b))

/-- Cofinal thresholds bound the survivors along any sequence, regardless of
the cardinality of the ambient model. -/
theorem mk_point_le_continuum (cofinal : l.order.Cofinal) (p : ℕ → M) :
    #(Point l p) ≤ 𝔠 := by
  by_contra! big
  obtain ⟨i, F, size, pairs⟩ := exists_uniform_level big _ (exists_light_level cofinal)
  let edge (a : Point l p) := a.out.edge i
  let U := F.biUnion edge
  have listed (a : Point l p) := (a.out.follows.tail (Nat.zero_le i)).listed l
  have vert : ∀ x ∈ U, Vertex i x := by
    intro x hx
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hx
    obtain ⟨f, hf, eq⟩ := listed a
    obtain ⟨j, _, rfl⟩ := mem_image.mp (eq.symm ▸ ha : x ∈ Finset.univ.image f)
    exact hf.2.1 j
  have light : LightSet i (U : Set M) := by
    apply (l.weights.light_iff_pairs l.order vert).mpr
    intro x hx y hy
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
    obtain ⟨b, hb, hyb⟩ := mem_biUnion.mp hy
    exact pairs a ha b hb x hxa y hyb
  have sub : F.image edge ⊆ edgesOn l.toLocalLaws (i + 1) U := by
    intro A hA
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
    obtain ⟨f, hf, eq⟩ := listed a
    exact (mem_edgesOn l.toLocalLaws).mpr ⟨subset_biUnion_of_mem edge ha, f, hf.1, eq⟩
  have bound := (Finset.card_le_card sub).trans (edgesOn_bound l.toLocalLaws U vert light)
  rw [Finset.card_image_of_injective F (out_edge_injective i), size] at bound
  exact (Nat.not_succ_le_self _) bound

/-- A level-one representative uses just one vertex in the ambient structure. -/
theorem mk_point_le_carrier (l : Laws M) (p : ℕ → M) : #(Point l p) ≤ #M := by
  choose v _ hv using fun x : Point l p => x.out.singleton l
  apply mk_le_of_injective (f := v)
  intro x y eq
  apply out_edge_injective 0
  exact (hv x).trans (eq ▸ (hv y).symm)

/-- In particular, the height of the system on a marked path has cardinality
at most the continuum. -/
theorem system_height_card_le_continuum [DecidableEq (Point l p)]
    (cofinal : l.order.Cofinal) (path : MarkedPath p) {ξ : Ordinal.{0}}
    (h : (system cofinal path).IsHeight ξ) : ξ.card ≤ 𝔠 :=
  ((system cofinal path).card_le_of_active h.2).trans (mk_point_le_continuum cofinal p)

/-- On a carrier of size κ the unique height is below the successor
cardinal of min(κ, 𝔠), regarded as an initial ordinal. -/
theorem system_height_bounded [DecidableEq (Point l p)]
    (cofinal : l.order.Cofinal) (path : MarkedPath p) :
    ∃! ξ, (system cofinal path).IsHeight ξ ∧ ξ.card ≤ min #M 𝔠 := by
  obtain ⟨ξ, h, unique⟩ := (system cofinal path).existsUnique_height
  exact ⟨ξ, ⟨h, ((system cofinal path).card_le_of_active h.2).trans
    (le_min (mk_point_le_carrier l p) (mk_point_le_continuum cofinal p))⟩,
    fun η w => unique η w.1⟩

/-- Under CH even arbitrarily large path models stop strictly before ω₂. -/
theorem system_height_lt_omega_two_of_ch [DecidableEq (Point l p)]
    (cofinal : l.order.Cofinal) (path : MarkedPath p) (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    {ξ : Ordinal.{0}} (h : (system cofinal path).IsHeight ξ) : ξ < Ordinal.omega 2 := by
  have bound := (system_height_card_le_continuum cofinal path h).trans ch.le
  simpa only [one_add_one_eq_two] using (Ordinal.card_le_aleph_iff (y := 1)).mp bound

end Auxiliary.Survival

end VCSimpler.FO
