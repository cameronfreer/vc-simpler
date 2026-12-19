module

public import VCSimpler.FO.SupportRowTable

/-! # The §2 plan as a uniform schedule

The transport API uses the same plan, completed roots and numerical
entries as the gluing and face-completion modules.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceTransport
open Finset UnsignedCode SupportGrade SupportRow
open scoped Classical
noncomputable section

variable {ι X : Type} [DecidableEq ι] [DecidableEq X]
  {D : Diagram ι X} {I P Q : Finset ι} {i j : ι} {A B C W : Finset X}
  {r s : Seq X} {k t : ℕ} {J : Type} {L : Records X J} {R : Family ι X}

abbrev schedule (D : Diagram ι X) (L : Records X J) := plan D L
abbrev Completed (D : Diagram ι X) (L : Records X J) := Roots D L
abbrev value (D : Diagram ι X) (L : Records X J) := row D L

theorem Completed.sub (roots : Completed D L I) (qi : Q ⊆ I) : Completed D L Q :=
  fun j jq => roots j (qi jq)

theorem schedule_spec (h : D.Ready) (l : L.OnCells D) (hi : D.Ideal I)
    (roots : Completed D L I) (b : B ⊆ D.carrier I) :
    Sound D L (schedule D L) I B (schedule D L I B) ∧
    Base D L (schedule D L) I B (schedule D L I B) :=
  plan_spec h l hi roots b

theorem correct (h : D.Ready) (l : L.OnCells D) (hi : D.Ideal I)
    (roots : Completed D L I) : Correct D L (schedule D L) I :=
  fun _ b => (schedule_spec h l hi roots b).1

theorem earlier (h : D.Ready) (l : L.OnCells D) (roots : Completed D L I) :
    Earlier D L (schedule D L) I :=
  fun _ hq lt => correct h l hq (roots.sub lt.1)

/-- Empty roots need no preassigned row. This also covers the initial
cell of a diagram all of whose nonempty roots are internal. -/
theorem completed_internal (h : D.Ready) (l : L.OnCells D)
    (internal : ∀ j ∈ I, D.root j = ∅ ∨ ∃ i ∈ D.pred j, D.root j ⊆ D.cell i) :
    Completed D L I :=
  roots_internal h l internal

theorem value_spec (h : D.Ready) (l : L.OnCells D) (hi : D.Ideal I)
    (roots : Completed D L I) (b : B ⊆ D.carrier I) :
    (∀ x ∈ B, 0 < value D L I B x ∧ value D L I B x ≤ D.grade I B) ∧
    (∀ x ∉ B, value D L I B x = 0) ∧
    ∀ t, (B.filter fun x => t ≤ value D L I B x) = schedule D L I B t :=
  row_spec h l hi roots b

theorem value_within (h : D.Ready) (l : L.OnCells D) (hi : D.Ideal I) (roots : Completed D L I)
    (hq : D.Ideal Q) (qi : Q ⊆ I) (b : B ⊆ D.carrier Q) :
    value D L I B = value D L Q B :=
  row_within h l hi roots hq qi b

end
end VCSimpler.FO.Unsigned.FaceTransport
