module

public import VCSimpler.FO.FaceStageModel
public import VCSimpler.FO.FaceStageCountTransfer
public import VCSimpler.FO.FaceStageRank
import VCSimpler.FO.TerminalConstruction

/-! # The exact spectrum of deletion heights and total number of processes -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide
open FirstOrder Cardinal Ordinal Auxiliary FacePool
open scoped Classical ENat

/-- Exhaustion at the prescribed infinite ordinal, with the exact ranks
and any specified number of unused centers, including infinity. -/
theorem exhausted_graph (V : Type) (α : Ordinal.{0})
    (large : ℵ₀ ≤ α.card) (small : α.card ≤ 𝔠) (room : α.card ≤ #V) (k : ℕ∞) :
    ∃ G : SimpleGraph V, (letI := HubFormulas.model G; V ⊨ graphTheory) ∧
      unusedCount G = k ∧ InfiniteSystemAt G α ∧ processRank G = ω + 1 + α ∧
      graphInternalRank G = (if Order.IsSuccLimit α then ω + 1 + α else ω + 1 + α + 1) ∧
      (Uncountable V → Rigid G) := by
  obtain ⟨X,dec,A,size,ht,last,e,⟨L⟩⟩ := Unsigned.FaceBoundary.represented_height large small
  let _ := dec
  have gen := generator_card large
  let _ : Infinite (α.ToType × ℕ) := aleph0_le_mk_iff.mp (large.trans gen.ge)
  let _ : Infinite X := aleph0_le_mk_iff.mp (large.trans size.ge)
  obtain ⟨G,sat,c,r,rig⟩ := L.realize_faces (gen.le.trans room) k
  obtain ⟨a,b⟩ := r.ranks sat ht
  have no : ¬ Unsigned.System.Terminal.LowAt A.atlas.system α := by
    rintro ⟨x,hx,_⟩
    rw [last] at hx
    exact hx
  have K := (Unsigned.System.LinearLabels.exhausted_iff A.atlas.system _).mpr last
  rw [ite_eq_right no] at a
  simp only [a,K,true_and] at b
  exact ⟨G,sat,c,r.isHeight ht,a,b,rig⟩

theorem infinite_height (V : Type) (α : Ordinal.{0})
    (large : ℵ₀ ≤ α.card) (small : α.card ≤ 𝔠) (room : α.card ≤ #V) :
    ∃ G : SimpleGraph V, (letI := HubFormulas.model G; V ⊨ graphTheory) ∧
      InfiniteSystemAt G α := by
  obtain ⟨G,sat,_,h,_⟩ := exhausted_graph V α large small room 0
  exact ⟨G,sat,h⟩

theorem joint_exhausted (V : Type) (α : Ordinal.{0})
    (large : ℵ₀ ≤ α.card) (small : α.card ≤ 𝔠) (room : α.card ≤ #V) :
    let r := ω + 1 + α
    #(jointOn V r (if Order.IsSuccLimit α then r else r + 1)) = ℵ₀ := by
  obtain ⟨G,sat,_,h,a,b,_⟩ := exhausted_graph V α large small room 0
  have eq := count_joint_on sat h
  rwa [a,b] at eq

theorem counts_at_uncountable_limit (V : Type) {θ : Ordinal.{0}}
    (high : ω₁ ≤ θ) (lim : Order.IsSuccLimit θ) (small : θ.card ≤ 𝔠)
    (room : θ.card ≤ #V) :
    #(jointOn V θ θ) = ℵ₀ ∧ #(atRankOn V θ) = ℵ₀ ∧ #(atInternalOn V θ) = ℵ₀ := by
  have inf := Ordinal.card_le_card (omega0_lt_omega_one.le.trans high)
  rw [card_omega0] at inf
  exact counts_on_of_uncountable_limit high lim (joint_exhausted V θ inf small room)

/-- In particular there are countably infinitely many processes with
both ranks equal to ω₁, already on a carrier of size ℵ₁. -/
theorem counts_at_omega_one :
    Cardinal.mk ↥(realizedProcesses {ω₁} ∩ internalProcesses ω₁) = ℵ₀ ∧
      #(realizedProcesses {ω₁}) = ℵ₀ ∧ #(internalProcesses ω₁) = ℵ₀ := by
  have h := counts_at_uncountable_limit (ω₁).ToType (θ := ω₁) le_rfl
    (Cardinal.isSuccLimit_omega 1) (by rw [card_omega]; exact aleph_one_le_continuum)
    (by simp)
  exact counts_of_jointOn h.1

end VCSimpler.FO.TriangleGraph.Wide
