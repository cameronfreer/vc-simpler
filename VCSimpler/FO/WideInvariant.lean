module

public import VCSimpler.FO.WideInvariantSystem
public import VCSimpler.FO.WideCompareStage
public import VCSimpler.FO.GraphProcesses
public import VCSimpler.FO.UnusedAgreement

/-! # Deletion invariants of potentially isomorphic path models

A singleton gives a surviving edge in the generated diagram. One more
node then places an arbitrary finite request in its end block. The next
move reads the current row at the earlier stopping cut.
-/

@[expose] public section

namespace VCSimpler.FO

open FirstOrder Finset Ordinal TauCeti Auxiliary Auxiliary.Survival
open Unsigned.System Unsigned.System.Terminal
open TriangleGraph.CutLift (Center)
open scoped Classical TriangleGraph

attribute [local instance] LabelRead.decoded LabelRead.centerDec

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {A : Auxiliary.Laws (Center G)} {B : Auxiliary.Laws (Center H)}
  {p : ℕ → Center G} {q : ℕ → Center H}
  {c : A.order.Cofinal} {d : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {ξ α β : Ordinal.{0}}

namespace Auxiliary.WideCompare

/-- A level-one representative in the tuple keeps its run inside
every generated diagram of the tuple. -/
private theorem nonempty_end {i n : ℕ} {a : Fin n → Center G} {F : Finset (Run p)}
    (s : LabelRead.Suitable A p i a F) (hp : MarkedPath p) (j : Fin n) {r : Run p}
    (hr : r.edge 0 = {a j}) : F.Nonempty := by
  have named : a j ∉ Exceptional.unused (Center G) :=
    fun h => h (.vertices 0) (LabelRead.run_vertex A r 0 (hr.symm ▸ mem_singleton_self _))
  have first : (r.edge 0 : Set (Center G)) ⊆ LabelRead.generated p 0 a := by
    rw [hr, coe_singleton, Set.singleton_subset_iff]
    exact LabelRead.coord_mem p 0 a j named
  exact image_nonempty.mp ⟨_, s.point_mem (LabelRead.follow A hp first (Nat.zero_le i))⟩

/-- Two moves suffice to include the entire request, regardless of its size. -/
private theorem cover_in_two_moves (c : A.order.Cofinal) (hp : MarkedPath p)
    (start : Depth (ξ + 1 + 1) (Fin.elim0 : Fin 0 → Center G) (Fin.elim0 : Fin 0 → Center H))
    (U : Finset (Point A p)) :
    ∃ n, ∃ (a : Fin n → Center G) (b : Fin n → Center H), Depth ξ a b ∧
      ∀ {j F}, LabelRead.Suitable A p j a F → U ⊆ F.image (point A) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, _⟩
  · exact ⟨0, _, _, start.mono ((lt_add_one ξ).le.trans (lt_add_one _).le),
      fun _ => empty_subset _⟩
  obtain ⟨u, _, hu⟩ := x.out.singleton A
  obtain ⟨v, move⟩ := start.move u
  let a := Fin.snoc (α := fun _ => Center G) (Fin.elim0 : Fin 0 → Center G) u
  obtain ⟨F, _, i, h⟩ := LabelRead.eventually_suitable (A := A) c hp a
  have s := h i le_rfl
  have ne := nonempty_end s hp (Fin.last 0) (hu.trans (by simp only [a, Fin.snoc_last]))
  obtain ⟨z, _, hit⟩ := s.one_node hp ne U
  obtain ⟨w, step⟩ := move.move z
  exact ⟨2, _, _, step, hit⟩

theorem Reads.coversAt (read : Reads (A := A) (B := B) c d hp hq ξ)
    (start : Depth (ξ + 1 + 1 + 1)
      (Fin.elim0 : Fin 0 → Center G) (Fin.elim0 : Fin 0 → Center H)) :
    CoversAt (system (l := A) c hp) (system (l := B) d hq) ξ := by
  intro U
  obtain ⟨n, a, b, step, hit⟩ := cover_in_two_moves (A := A) c hp start U
  obtain ⟨_, _, i, l⟩ := LabelRead.eventually_suitable (A := A) c hp a
  obtain ⟨_, _, j, r⟩ := LabelRead.eventually_suitable (A := B) d hq b
  have s := l (max i j) (le_max_left ..)
  obtain ⟨m, _, left, _, prior, row⟩ := read.row step s (r _ (le_max_right ..))
  exact ⟨m, by rw [left]; exact hit s, prior, row⟩

end Auxiliary.WideCompare

namespace TriangleGraph.Wide

open WideCompare

variable (hs : (system (l := A) c hp).IsHeight α)
  (ht : (system (l := B) d hq).IsHeight β)
include hs ht

/-- Agreement at one explicit depth suffices to recover all three
invariants. The height need not be countable. -/
theorem invariants_of_agree
    (agree : @BFEquiv HubFormulas.lang _ V W (HubFormulas.model G) (HubFormulas.model H)
      (ω + 1 + min α β + 3) 0 Fin.elim0 Fin.elim0) :
    let s := system (l := A) c hp
    let t := system (l := B) d hq
    α = β ∧ s.K (s.remaining α) = t.K (t.remaining β) ∧ (LowAt s α ↔ LowAt t β) := by
  have start : Depth (min α β + 1 + 1 + 1)
      (Fin.elim0 : Fin 0 → Center G) (Fin.elim0 : Fin 0 → Center H) := by
    unfold Depth
    rw [Subsingleton.elim (Subtype.val ∘ (Fin.elim0 : Fin 0 → Center G)) Fin.elim0,
      Subsingleton.elim (Subtype.val ∘ (Fin.elim0 : Fin 0 → Center H)) Fin.elim0]
    simpa only [show (3 : Ordinal.{0}) = 1 + 1 + 1 by norm_num, add_assoc] using agree
  have read := read_labels hs ht (min_le_left α β) (min_le_right α β)
  exact CoversAt.invariants hs ht (read.coversAt start) (read.symm.coversAt start.symm)

/-- Potential isomorphism of path models preserves the stopping ordinal,
the terminal grade and the existence of a low terminal entry. -/
theorem invariants_of_potentialIso
    (iso : @PotentialIso HubFormulas.lang V W (HubFormulas.model G) (HubFormulas.model H)) :
    let s := system (l := A) c hp
    let t := system (l := B) d hq
    α = β ∧ s.K (s.remaining α) = t.K (t.remaining β) ∧ (LowAt s α ↔ LowAt t β) := by
  let := HubFormulas.model G
  let := HubFormulas.model H
  exact invariants_of_agree hs ht (potentialIso_iff_bfEquiv_all.mp iso _)

/-- The graph process also determines the unused count. -/
theorem invariants_of_process_eq (sat : letI := HubFormulas.model G; V ⊨ graphTheory)
    (eq : graphProcess G = graphProcess H) :
    let s := system (l := A) c hp
    let t := system (l := B) d hq
    α = β ∧ unusedCount G = unusedCount H ∧
      s.K (s.remaining α) = t.K (t.remaining β) ∧ (LowAt s α ↔ LowAt t β) := by
  let := HubFormulas.model G
  let := HubFormulas.model H
  have iso := ((graphProcess_eq_iff sat).mp eq).2
  obtain ⟨height, rest⟩ := invariants_of_potentialIso hs ht iso
  exact ⟨height, unusedCount_of_agree (potentialIso_iff_bfEquiv_all.mp iso _), rest⟩

end TriangleGraph.Wide

/-- Height equality without choosing the paths in the statement. -/
theorem Auxiliary.GraphHeight.eq_of_potentialIso (g : GraphHeight G α) (h : GraphHeight H β)
    (iso : @PotentialIso HubFormulas.lang V W (HubFormulas.model G) (HubFormulas.model H)) :
    α = β := by
  obtain ⟨_, _, _, _, hs⟩ := g
  obtain ⟨_, _, _, _, ht⟩ := h
  exact (TriangleGraph.Wide.invariants_of_potentialIso hs ht iso).1

end VCSimpler.FO
