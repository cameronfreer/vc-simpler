module

public import VCSimpler.FO.AuxiliaryContinuousReduction
public import VCSimpler.FO.AuxiliaryCenterDiagram
public import Mathlib.Data.Nat.Nth
import Mathlib.Topology.LocallyConstant.Basic

/-! # Continuously numbering the centers of T-models

A center and a tip each have finite witnesses. Thus the role of every fixed
vertex is locally constant. The center of rank n is determined by the roles
up to and including that vertex.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open TriangleGraph
open scoped Topology

section Roles

variable {G : NatModel graphTheory} {x y z : ℕ}

private theorem eventually_adj (h : G.graph.Adj x y) :
    ∀ᶠ H in 𝓝 G, H.graph.Adj x y := by
  classical
  have c := NatModel.continuous_iff_adj.mp (continuous_id (X := NatModel graphTheory)) x y
  exact (((IsLocallyConstant.iff_continuous _).mpr c).eventually_eq G).mono fun _ e =>
    (decide_eq_decide.mp e).mpr h

private theorem eventually_tri (h : Tri G.graph x y z) :
    ∀ᶠ H in 𝓝 G, Tri H.graph x y z :=
  (eventually_adj h.1).and ((eventually_adj h.2.1).and (eventually_adj h.2.2))

private theorem eventually_owner (h : Owner G.graph x) :
    ∀ᶠ H in 𝓝 G, Owner H.graph x := by
  obtain ⟨a, b, c, d, t, u, ha, hb⟩ := h
  exact ((eventually_tri t).and (eventually_tri u)).mono fun _ e =>
    ⟨a, b, c, d, e.1, e.2, ha, hb⟩

/-- A noncenter can also be recognized by a finite witness, namely a
triangle with a different center. -/
theorem eventually_owner_iff (G : NatModel graphTheory) (x : ℕ) :
    ∀ᶠ H in 𝓝 G, Owner H.graph x ↔ Owner G.graph x := by
  by_cases h : Owner G.graph x
  · exact (eventually_owner h).mono fun _ ho => iff_of_true ho h
  · obtain ⟨o, y, ho, t⟩ := ((graph_partition G.graph G.satisfies).roles x).mpr h
    exact ((eventually_owner ho).and (eventually_tri t)).mono fun H e =>
      iff_of_false (((graph_partition H.graph H.satisfies).roles x).mp ⟨o, y, e.1, e.2⟩) h

end Roles

/-- List the center vertices in increasing order of their numbers in the graph. -/
noncomputable def enumerateCenters (G : NatModel graphTheory) : ℕ → ℕ :=
  Nat.nth (Owner G.graph)

private theorem owners_infinite (G : NatModel graphTheory) :
    (Set.ofPred (Owner G.graph)).Infinite :=
  Set.infinite_coe_iff.mp (graph_partition G.graph G.satisfies).centers

theorem enumerateCenters_strictMono (G : NatModel graphTheory) :
    StrictMono (enumerateCenters G) :=
  Nat.nth_strictMono (owners_infinite G)

theorem enumerateCenters_numbers (G : NatModel graphTheory) :
    Recovery.Numbers G.graph (enumerateCenters G) := by
  refine ⟨(enumerateCenters_strictMono G).injective, fun x => ?_⟩
  change x ∈ Set.ofPred (Owner G.graph) ↔ _
  rw [← Nat.range_nth_of_infinite (owners_infinite G)]
  exact exists_congr fun _ => eq_comm

theorem continuous_enumerateCenters : Continuous enumerateCenters := by
  classical
  apply continuous_pi
  intro n
  rw [← IsLocallyConstant.iff_continuous, IsLocallyConstant.iff_eventually_eq]
  intro G
  let x := enumerateCenters G n
  have h : ∀ᶠ H in 𝓝 G, ∀ i ∈ Set.Iic x, Owner H.graph i ↔ Owner G.graph i :=
    (Filter.eventually_all_finite (Set.finite_Iic x)).mpr fun i _ => eventually_owner_iff G i
  refine h.mono fun H agree => ?_
  have hx : Owner H.graph x :=
    (agree x Set.self_mem_Iic).mpr (Nat.nth_mem_of_infinite (owners_infinite G) n)
  have he : Nat.count (Owner H.graph) x = Nat.count (Owner G.graph) x := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    exact congrArg Finset.card (Finset.filter_congr fun i hi =>
      agree i (Set.mem_Iic.mpr (Finset.mem_range.mp hi).le))
  have rank : Nat.count (Owner H.graph) x = n :=
    he.trans (Nat.count_nth_of_infinite (owners_infinite G) n)
  exact (congrArg (Nat.nth (Owner H.graph)) rank.symm).trans (Nat.nth_count hx)

theorem centerNumber_eq_twice (n : ℕ) : centerNumber n = 2 * n := by
  change Equiv.natSumNatEquivNat (Sum.inl n) = _
  rw [Equiv.natSumNatEquivNat_apply, Sum.elim_inl]

/-- In the forward construction the fixed even addresses already form the
increasing enumeration. -/
@[simp] theorem enumerateCenters_graphReduction (M : SModel) :
    enumerateCenters (graphReduction M) = centerNumber := by
  have mono : StrictMono centerNumber := by
    intro i j h
    rw [centerNumber_eq_twice, centerNumber_eq_twice]
    omega
  apply ((enumerateCenters_strictMono _).range_inj_of_wellFoundedLT mono).mp
  rw [enumerateCenters, Nat.range_nth_of_infinite (owners_infinite (graphReduction M))]
  ext x
  exact ((graphOfConfiguration_presents M.val).owner x).trans (exists_congr fun _ => eq_comm)

end VCSimpler.FO.Auxiliary
