module

public import VCSimpler.FO.ZeroTerminal
public import VCSimpler.FO.HighWitness
public import VCSimpler.FO.GraphProcesses
public import VCSimpler.FO.TerminalWitness

/-! # Distinct realized processes at a fixed deletion height

The terminal grade is visible in the isomorphism type even when the
height and the number of unused centers are fixed. The ranks of the
processes need not be equal to the deletion height.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open Ordinal Cardinal Auxiliary Unsigned.System Unsigned.System.LinearLabels
open scoped ENat

variable {α : Ordinal.{0}} {M N : NatModel graphTheory}

/-- A countable path model with the prescribed deletion height and grade. -/
def TerminalGrade (M : NatModel graphTheory) (α : Ordinal.{0}) (k : ℕ∞) : Prop :=
  ∃ s : Unsigned.System ℕ, RealizesSystem M s ∧ s.IsHeight α ∧ s.K (s.remaining α) = k

theorem TerminalGrade.infinite {k} (h : TerminalGrade M α k) : InfiniteSystemAt M.graph α := by
  obtain ⟨_,a,b,_⟩ := h
  exact a.infinite b

theorem TerminalGrade.eq_of_process {k l} (a : TerminalGrade M α k) (b : TerminalGrade N α l)
    (same : graphProcess M.graph = graphProcess N.graph) : k = l := by
  obtain ⟨s,c,_,ks⟩ := a
  obtain ⟨t,d,_,kt⟩ := b
  obtain ⟨e⟩ := (NatModel.isoClass_eq _ _).mp ((process_eq_nat M N).mp same)
  obtain ⟨f⟩ := c.iso d e
  exact ks.symm.trans ((f.K_eq (f.remaining_iff α)).symm.trans kt)

/-- Within the infinite survivor systems the only missing combination
is height zero and grade zero. -/
theorem terminal_grade_iff (small : α < ω₁) (k u : ℕ∞) :
    (∃ M : NatModel graphTheory, TerminalGrade M α k ∧ unusedCount M.graph = u) ↔
      0 < α ∨ k ≠ 0 := by
  constructor
  · rintro ⟨M,⟨s,_,_,grade⟩,_⟩
    rcases eq_or_lt_of_le (show 0 ≤ α from bot_le) with e | pos
    · subst α
      right
      intro e
      have h := (exhausted_iff s _).mp (grade.trans e)
      rw [remaining_zero] at h
      exact Set.univ_nonempty.ne_empty h
    exact .inl pos
  intro allowed
  suffices ∃ s : Unsigned.System ℕ, s.IsHeight α ∧ s.K (s.remaining α) = k by
    obtain ⟨s,h,e⟩ := this
    obtain ⟨M,a,b⟩ := realize_system_nat s u
    exact ⟨M,⟨s,a,h,e⟩,b⟩
  by_cases h : k = ⊤
  · subst k
    have := (Cardinal.countable_Iio_of_lt_omega_one small).to_subtype
    let : Countable α.ToType :=
      Function.Injective.countable (ToType.mk (o := α)).symm.injective
    obtain ⟨s,m,g⟩ := Unsigned.LabelLift.generic α.ToType
    exact ⟨s,by rw [← w_toType α]; exact g.isHeight,by rw [← w_toType α]; exact g.terminal_grade⟩
  obtain ⟨n,rfl⟩ := ENat.ne_top_iff_exists.mp h
  rcases eq_or_lt_of_le (show 0 ≤ α from bot_le) with e | pos
  · subst α
    exact realize_grade_zero_height_of_pos n (Nat.pos_of_ne_zero fun e =>
      (allowed.resolve_left (lt_irrefl _)) (by simp [e]))
  obtain ⟨s,_,height,grade,_⟩ := realize_finite_grade pos small n
  exact ⟨s,height,grade⟩

/-- The two extreme grades each determine a single process once the
height and unused count are fixed. -/
theorem TerminalGrade.process_eq_extreme {k : ℕ∞}
    (a : TerminalGrade M α k) (b : TerminalGrade N α k)
    (same : unusedCount M.graph = unusedCount N.graph) (extreme : k = 0 ∨ k = ⊤) :
    graphProcess M.graph = graphProcess N.graph := by
  obtain ⟨s,x,hs,ks⟩ := a
  obtain ⟨t,y,ht,kt⟩ := b
  have iso : Nonempty (Iso s t) := by
    rcases extreme with rfl|rfl
    · exact Unsigned.System.Terminal.exhausted_iso hs ht
        ((exhausted_iff s _).mp ks) ((exhausted_iff t _).mp kt)
    obtain ⟨e,_⟩ := Unsigned.System.Terminal.unbounded_iso hs ht ks kt
    exact ⟨e⟩
  exact (process_eq_nat _ _).mpr ((NatModel.isoClass_eq _ _).mpr
    (x.iso_of_system_iso y same iso.some))

/-- No choice of presentation is needed to define the family. -/
def heightProcesses (α : Ordinal.{0}) (u : ℕ∞) : Set Process :=
  {p | ∃ M : NatModel graphTheory, InfiniteSystemAt M.graph α ∧
    unusedCount M.graph = u ∧ graphProcess M.graph = p}

theorem countable_heightProcesses (small : α < ω₁) (u : ℕ∞) :
    (heightProcesses α u).Countable := by
  have h := (countingAndMatching.fibres α small).image
    (fun q : NatModel.Types graphTheory => graphProcess q.out.graph)
  apply h.mono
  rintro _ ⟨M,sys,_,rfl⟩
  exact ⟨M.isoClass,⟨M,sys,rfl⟩,(process_eq_nat _ _).mpr (Quotient.out_eq M.isoClass)⟩

/-- Distinct terminal grades give distinct processes even though all the
graphs agree to depth α. -/
theorem terminal_family (pos : 0 < α) (small : α < ω₁) (u : ℕ∞) :
    ∃ G : ℕ∞ → NatModel graphTheory,
      (∀ k, TerminalGrade (G k) α k ∧ unusedCount (G k).graph = u) ∧
      (∀ i j, NatModel.Agree α (G i).graph (G j).graph) ∧
      Function.Injective (fun k => graphProcess (G k).graph) := by
  choose G grades unused using fun k => (terminal_grade_iff small k u).mpr (.inl pos)
  refine ⟨G,fun k => ⟨grades k,unused k⟩,fun i j => ?_,fun i j => (grades i).eq_of_process (grades j)⟩
  exact countingAndMatching.agree α small _ _ _ _ (grades i).infinite (grades j).infinite
    le_rfl le_rfl ((unused i).trans (unused j).symm)

/-- At every countable deletion height, including zero, fixing the
unused count still leaves exactly countably many realized processes. -/
theorem count_heightProcesses (small : α < ω₁) (u : ℕ∞) :
    #(heightProcesses α u) = ℵ₀ := by
  have := (countable_heightProcesses small u).to_subtype
  choose G grades unused using fun n : ℕ =>
    (terminal_grade_iff small (↑(n + 1) : ℕ∞) u).mpr (.inr (by simp))
  let f (n : ℕ) : heightProcesses α u :=
    ⟨_,G n,(grades n).infinite,unused n,rfl⟩
  have : Infinite (heightProcesses α u) := by
    apply Infinite.of_injective f
    intro n m eq
    exact Nat.succ.inj (Nat.cast_injective (R := ℕ∞)
      ((grades n).eq_of_process (grades m) (congrArg Subtype.val eq)))
  exact mk_eq_aleph0 _

end VCSimpler.FO.TriangleGraph.Wide
