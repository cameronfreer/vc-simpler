module

public import VCSimpler.FO.FaceTailHeight
public import VCSimpler.FO.FaceTailGenerators
public import VCSimpler.FO.FaceTailPatches
public import VCSimpler.FO.FaceStageSpectrum
import VCSimpler.FO.TerminalConstruction

/-! # Realizing the successor internal rank by leaving survivors -/

@[expose] public section
namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder Cardinal Ordinal Auxiliary FacePool Unsigned.FaceBoundary OrderMarkers
open Unsigned.System.LinearLabels
open scoped Classical ENat

/-- A graph realizing the well-founded part of any order with a nonempty
ill-founded tail. The survivor system has unbounded terminal grade. The
unused count can be chosen freely, with rigidity on uncountable carriers. -/
theorem tail_graph (V J : Type) [LinearOrder J] (tail : (wfPart J)ᶜ.Nonempty)
    (small : #(J × ℕ) ≤ 𝔠) (room : #(J × ℕ) ≤ #V) (k : ℕ∞) :
    ∃ G : SimpleGraph V, (letI := HubFormulas.model G; V ⊨ graphTheory) ∧
      unusedCount G = k ∧ InfiniteSystemAt G (w J) ∧
      processRank G = ω + 1 + w J ∧ graphInternalRank G = ω + 1 + w J + 1 ∧
      (Uncountable V → Rigid G) ∧
      ∃ (X : Type) (_ : DecidableEq X) (S : Unsigned.System X),
        #X = #(J × ℕ) ∧ RealizesOn G S ∧ S.IsHeight (w J) ∧ S.K (S.remaining (w J)) = ⊤ := by
  obtain ⟨F,good,sub,old,bounded⟩ :=
    patches_rounds (Prod.fst : J × ℕ → J)
  let A := assembled F Prod.fst good sub
  obtain ⟨gen,L,amb,stamp,_,bounds⟩ := assembled_bounded F good sub bounded
  let _ : DecidableEq (AssembledPoint F) := fun x y => Subtype.instDecidableEq x y
  obtain ⟨h,_,top,no⟩ := L.height_tail amb.presented stamp bounds tail
  change ¬ Unsigned.System.Terminal.LowAt A.atlas.system (w J) at no
  change A.atlas.system.K (A.atlas.system.remaining (w J)) = ⊤ at top
  let _ : Nonempty J := ⟨tail.choose⟩
  let _ : Infinite (AssembledPoint F) := Infinite.of_injective _ gen.injective
  have shape := Shape.of_traces A faceSize rfl rfl faceSize_mono (assembled_padded F Prod.fst good sub)
    (assembled_traces F Prod.fst good sub old)
  obtain ⟨e,⟨r⟩⟩ := shape.represent small
  obtain ⟨G,sat,c,real,rig⟩ := r.realize_faces room k
  obtain ⟨a,b⟩ := real.ranks sat h
  rw [ite_eq_right no] at a
  simp [a,top] at b
  exact ⟨G,sat,c,real.isHeight h,a,b,rig,AssembledPoint F,inferInstance,A.atlas.system,
    A.card_eq gen,real,h,top⟩

/-- Rounds of order type α followed by the reverse natural order give
a system of height α with a nonempty terminal remainder and no low entry. -/
theorem joint_tail (V : Type) (α : Ordinal.{0})
    (large : ℵ₀ ≤ α.card) (small : α.card ≤ 𝔠) (room : α.card ≤ #V) :
    #(jointOn V (ω + 1 + α) (ω + 1 + α + 1)) = ℵ₀ := by
  have size := augmented_card large
  obtain ⟨G,sat,_,h,a,b,_⟩ := tail_graph V (Augment α.ToType) (tail_nonempty _)
    (size.trans_le small) (size.trans_le room) 0
  have count := count_joint_on sat h
  rwa [a,b,w_augmented] at count

/-- At every admissible uncountable rank the internal rank can be one higher. -/
theorem joint_succ (V : Type) (θ : Ordinal.{0}) (high : ω₁ ≤ θ) (fit : θ.card ≤ min #V 𝔠) :
    #(jointOn V θ (θ+1)) = ℵ₀ := by
  have inf := Ordinal.card_le_card (omega0_lt_omega_one.le.trans high)
  rw [card_omega0] at inf
  have absorb : ω + 1 + θ = θ := (isPrincipal_add_omega 1).add_eq_right_of_le
    ((Cardinal.isSuccLimit_omega 1).add_one_lt omega0_lt_omega_one) high
  simpa only [absorb] using joint_tail V θ inf (fit.trans (min_le_right _ _))
    (fit.trans (min_le_left _ _))

end VCSimpler.FO.TriangleGraph.Wide
