module

public import VCSimpler.FO.ReadRound
public import VCSimpler.FO.OrbitLow
public import VCSimpler.FO.SurvivorRank
public import VCSimpler.FO.EqualTerminalGraph

/-! # The terminal row and the last possible rank increase -/

@[expose] public section

namespace VCSimpler.FO

open Finset Ordinal
open scoped Classical ENat

namespace Unsigned.System

open Terminal BlockMatch LinearLabels.Copy

variable {X : Type} [DecidableEq X] {s : System X} {α β : Ordinal.{0}}
  {d : BlockMatch s s}

/-- Without a low entry, every terminal entry still in use is forced. -/
theorem terminal_value (high : ¬ LowAt s α) {x} (hx : x ∈ s.remaining α) :
    s.b (s.remaining α) x = s.K (s.remaining α) := by
  refine le_antisymm (iSup_le fun i => ?_) (not_lt.mp fun lt => high ⟨_,hx,lt⟩)
  exact ((s.round (s.remaining α)).bound i x).trans
    (le_iSup (fun j => ((s.round (s.remaining α)).H j : ℕ∞)) i)

/-- A finite family that is exhausted at a limit is exhausted earlier. -/
theorem gone_before (lim : Order.IsSuccLimit α) (stop : s.remaining α = ∅)
    (D : Finset X) : ∃ β < α, ∀ x ∈ D, x ∉ s.remaining β := by
  induction D using Finset.induction_on with
  | empty => exact ⟨0,lim.bot_lt,by simp⟩
  | @insert x D _ ih =>
    obtain ⟨β,hβ,gone⟩ := ih
    have no : x ∉ s.remaining α := by simp [stop]
    rw [s.remaining_limit lim] at no
    simp only [Set.mem_iInter,not_forall] at no
    obtain ⟨γ,hγ,hx⟩ := no
    refine ⟨max β γ, max_lt hβ hγ, ?_⟩
    intro y hy h
    rcases mem_insert.mp hy with rfl|hy
    · exact hx (s.remaining_anti (le_max_right _ _) h)
    · exact gone y hy (s.remaining_anti (le_max_left _ _) h)

/-- Records on an exhausted root cannot acquire any further marks. -/
theorem BlockMatch.Before.all_of_gone (h : Before β d)
    (gone : ∀ x ∈ d.leftBlock.val, x ∉ s.remaining β) : Agrees s.label s.label d := by
  intro i
  have hx := gone (d.left i) (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  have ne : marks s β (d.left i) ≠ none := by
    rw [← rem_marks] at hx
    exact hx
  obtain ⟨⟨j,k⟩,eq⟩ := Option.ne_none_iff_exists'.mp ne
  obtain ⟨l,rfl⟩ := ToType.mk.surjective j
  exact ((encode_eq_some_iff l k _).mp ((h i).trans eq)).trans
    ((encode_eq_some_iff l k _).mp eq).symm

variable [Countable X] [Infinite X]

/-- The label condition alone suffices when the terminal row is constant. -/
theorem iso_of_no_low (height : s.IsHeight α) (high : ¬ LowAt s α) (prior : Before α d) :
    ∃ e : Iso s s, ∀ x y, d.rel x y → e x = y := by
  obtain ⟨e,he,_⟩ := iso_over_of_row height height rfl Iff.rfl prior (by
    intro i hi
    exact (terminal_value high ((prior.present ⟨i,rfl,rfl⟩).mp hi)).trans
      (terminal_value high hi).symm)
  exact ⟨e,he⟩

end Unsigned.System

namespace Auxiliary.LevelOneOrbit

open FirstOrder TauCeti Survival Unsigned.System.Terminal

variable {M : Type} [lang.Structure M] [DecidableEq M] [Countable M] (A : Laws M)
  (c : A.order.Cofinal) {p : ℕ → M} [DecidableEq (Point A p)] [Infinite (Point A p)]
  (hp : MarkedPath p) {α : Ordinal.{0}}

/-- A low point and a full point survive every round. They agree through
the whole shifted height yet belong to distinct orbits. -/
theorem low_lt_rank (height : (system (l := A) c hp).IsHeight α)
    (low : LowAt (system (l := A) c hp) α) :
    ω + 1 + α < selfStabilizationOrdinal (L := lang) M := by
  obtain ⟨x,y,r,t,hx,hy,lr,lt,ne⟩ := exists_low_pair A c hp height low
  have eq := bf_of_record A c hp height le_rfl hx hy (by
    change Unsigned.System.LinearLabels.Copy.encode α _ = Unsigned.System.LinearLabels.Copy.encode α _
    rw [lr,lt])
  by_contra! le
  have small := (orbitRank_le_selfStabilizationOrdinal (L := lang) ![x]).trans le
  obtain ⟨e,h⟩ := (mem_orbitStable_iff_of_countable ..).mp ((orbitRank_le_iff ..).mp small) _ eq
  exact ne ⟨e,congrFun h 0⟩

end Auxiliary.LevelOneOrbit

end VCSimpler.FO
