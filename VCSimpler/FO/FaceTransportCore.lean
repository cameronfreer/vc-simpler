module

public import VCSimpler.FO.FaceTransportInactive

/-! # Canonical rows on the active core

A labelled early departure fixes the cap. With a tied maximum we lift
its row through the predecessor ideal using the least policy. When all
cells have smaller grades we use the constant cap.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.FaceTransport
open Finset UnsignedCode SupportGrade SupportRow
open scoped Classical
noncomputable section

variable {ι X : Type} [DecidableEq ι] [DecidableEq X]
  {D : Diagram ι X} {I P Q : Finset ι} {i j : ι} {A B C W : Finset X}
  {r s : Seq X} {k t : ℕ} {J : Type} {L : Records X J} {R : Family ι X}

theorem base_exists (h : D.Ready) (l : L.OnCells D) (hi : D.Ideal I)
    (pr : Earlier D L R I) (roots : ∀ j ∈ I, RootRows D R j) (b : B ⊆ D.carrier I) :
    ∃ r, Sound D L R I B r ∧ Base D L R I B r := by
  by_cases full : D.core I B = I
  · by_cases early : ∃ z, Early D L I B z
    · obtain ⟨r,a⟩ := core_early h.coherent hi full l pr early.choose_spec
      exact ⟨r,a,fun _ none => (none early).elim⟩
    rcases h.coherent.core_cases hi full with ⟨j,hj,eq,tie⟩ | small
    · exact core_principal_base h hi pr b full early (roots j hj) eq tie
    exact ⟨_,constant_good hi full early small,fun _ _ =>
      ⟨fun _ => rfl,fun j hj e => ((small j hj).ne e).elim⟩⟩
  obtain ⟨j,mx,e⟩ := inactive_max h.coherent hi full
  have step := inactive (R := R) (B := B) h l mx.2 (notMem_erase _ _) (erase_pre hi mx.1)
  rw [insert_erase mx.1] at step
  obtain ⟨r,a⟩ := step pr (roots j mx.1) b e
  exact ⟨r,a,fun eq => (full eq).elim⟩

theorem Base.transfer {S : Family ι X} (g : Base D L R I B r) (hi : D.Ideal I)
    (same : ∀ Q, D.Ideal Q → Q ⊂ I → R Q = S Q) : Base D L S I B r := by
  intro full no
  refine ⟨(g full no).1,fun j hj eq => ?_⟩
  rw [(g full no).2 j hj eq]
  unfold across
  rw [same _ (D.ideal_pred j) ⟨hi hj,fun rev => D.irrefl j (rev hj)⟩]

end
end VCSimpler.FO.Unsigned.FaceTransport
