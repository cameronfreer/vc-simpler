module

public import VCSimpler.FO.ReadRound
public import VCSimpler.FO.EqualTerminalMatch

/-! # Recovering deletion invariants from finite matches

At a common cut it suffices to cover finite requests separately in each
direction. The block matches need not be coherent across requests.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System

open Finset LinearLabels LinearLabels.Copy BlockMatch Terminal
open scoped Classical ENat

variable {X Y : Type} [DecidableEq X] [DecidableEq Y] {s : System X} {t : System Y}
  {ξ α β : Ordinal.{0}}

/-- The earlier labels select the same surviving coordinates in both blocks. -/
theorem BlockMatch.Before.grade {p : BlockMatch s t} (h : Before ξ p) :
    (s.round (s.remaining ξ)).H p.leftBlock = (t.round (t.remaining ξ)).H p.flip.leftBlock := by
  have l := grade_of_realization (Realizes.of_enum s (marks s ξ) p.left p.closed)
  have r := grade_of_realization (Realizes.of_enum t (marks t ξ) p.right ((p.part _).mp p.closed))
  rw [show marks t ξ ∘ p.right = marks s ξ ∘ p.left from funext h] at r
  exact l.symm.trans ((p.grade _).symm.trans r)

/-- Cover each finite request with a match respecting all earlier labels
and the current entries of the remaining points. -/
def CoversAt (s : System X) (t : System Y) (ξ : Ordinal.{0}) : Prop :=
  ∀ U : Finset X, ∃ p : BlockMatch s t, U ⊆ p.leftBlock.val ∧ Before ξ p ∧
    ∀ i, p.left i ∈ s.remaining ξ →
      s.b (s.remaining ξ) (p.left i) = t.b (t.remaining ξ) (p.right i)

namespace CoversAt

theorem K_le (h : CoversAt s t ξ) : s.K (s.remaining ξ) ≤ t.K (t.remaining ξ) := by
  apply iSup_le
  intro C
  obtain ⟨p, sub, before, _⟩ := h C.val
  have le := (s.round (s.remaining ξ)).mono (show C ≤ p.leftBlock from sub)
  exact (ENat.natCast_le_natCast.mpr (le.trans_eq before.grade)).trans
    (le_iSup (fun D => ((t.round (t.remaining ξ)).H D : ℕ∞)) p.flip.leftBlock)

theorem entry (h : CoversAt s t ξ) {x : X} (mem : x ∈ s.remaining ξ) :
    ∃ y ∈ t.remaining ξ, s.b (s.remaining ξ) x = t.b (t.remaining ξ) y := by
  obtain ⟨p, sub, before, row⟩ := h {x}
  obtain ⟨i, _, rfl⟩ := mem_map.mp (sub (mem_singleton_self _))
  exact ⟨p.right i, (before.present (show p.rel (p.left i) (p.right i) from
    ⟨i, rfl, rfl⟩)).mp mem, row i mem⟩

theorem active (h : CoversAt s t ξ) (act : s.Active (s.remaining ξ)) :
    t.Active (t.remaining ξ) := by
  obtain ⟨top, x, mem, fin⟩ := act
  obtain ⟨y, live, eq⟩ := h.entry mem
  exact ⟨top_unique (top.ge.trans h.K_le), y, live, eq.symm.trans_ne fin⟩

theorem low (h : CoversAt s t ξ) (lt : LowAt s ξ) : LowAt t ξ := by
  obtain ⟨x, mem, lt⟩ := lt
  obtain ⟨y, live, eq⟩ := h.entry mem
  exact ⟨y, live, eq.symm.trans_lt (lt.trans_le h.K_le)⟩

/-- At the earlier stop the other system cannot still be active. -/
theorem invariants (hs : s.IsHeight α) (ht : t.IsHeight β)
    (forth : CoversAt s t (min α β)) (back : CoversAt t s (min α β)) :
    α = β ∧ s.K (s.remaining α) = t.K (t.remaining β) ∧ (LowAt s α ↔ LowAt t β) := by
  rcases lt_trichotomy α β with lt | rfl | lt
  · rw [min_eq_left lt.le] at back
    exact (hs.1 (back.active (ht.2 α lt))).elim
  · rw [min_self] at forth back
    exact ⟨rfl, le_antisymm forth.K_le back.K_le, forth.low, back.low⟩
  · rw [min_eq_right lt.le] at forth
    exact (ht.1 (forth.active (hs.2 β lt))).elim

end CoversAt

end VCSimpler.FO.Unsigned.System
