module

public import VCSimpler.FO.FaceRouteSystem
public import VCSimpler.FO.FaceSeed
public import VCSimpler.FO.FaceMultiplicity
import VCSimpler.FO.TerminalConstruction

/-! # The graph and its two ranks after extending a seed -/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels
open Finset Unsigned Auxiliary Auxiliary.Survival FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section

variable {G X M : Type} [DecidableEq G] [DecidableEq X] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} {L : Levels F e} [lang.Structure (Base G)]
  [lang.Structure M] [DecidableEq M]
  (f : Base G ↪[lang] M) (h : L.Placed) (l : Laws M)

open Cardinal Ordinal TriangleGraph TriangleGraph.Wide
open scoped ENat

include h l

omit [DecidableEq M] in
/-- Keeping the order fixed in the extension ensures that the same
thresholds are still cofinal. -/
theorem cofinal_of_old_order (old : ∀ x : M, InOrder x → x ∈ Set.range f) :
    l.order.Cofinal := by
  intro x hx
  obtain ⟨x,rfl⟩ := old x hx
  have mem : InOrder x := by
    have u : f ∘ ![x] = ![f x] := by funext i; fin_cases i; rfl
    rw [InOrder,InSort,← u,f.map_rel] at hx
    exact hx
  obtain ⟨k,le⟩ := h.cofinal x mem
  refine ⟨k,?_⟩
  have u : f ∘ ![th G k,x] = ![f (th G k),f x] := by funext i; fin_cases i <;> rfl
  rwa [← sent_value f h l k,Below,← u,f.map_rel,
    ← (h.threshold k _).mp (h.order.threshold_value k)]

variable {d : M → Ordinal.{0}} (D : Descends (route f) (Set.range f) d)
  (old : ∀ x : M, InOrder x → x ∈ Set.range f) {V : Type} (room : #M ≤ #V)

include D old room

/-- An extension satisfying S5 and descent yields a graph on any
sufficiently large carrier, with a prescribed number of unused centers. -/
theorem graph_of_extension (k : ℕ∞) :
    ∃ H : SimpleGraph V, (letI := HubFormulas.model H; V ⊨ graphTheory) ∧
      unusedCount H = k ∧ RealizesOn H F.atlas.system ∧ (Uncountable V → Rigid H) := by
  have co := cofinal_of_old_order f h l old
  obtain ⟨H,sat,c,⟨B,b,p,hp,⟨u⟩⟩,rig⟩ :=
    present_path_with_unused (A := l) co (marked_route f h) room k
  exact ⟨H,sat,c,⟨B,b,p,hp,⟨GenericGraphs.compose u
    (GenericGraphs.inverse (routeIso f h l co D))⟩⟩,rig⟩

/-- Compute the joint multiplicity for an exhausted seed. -/
theorem joint_of_extension [Infinite X] {α : Ordinal.{0}}
    (ht : F.atlas.system.IsHeight α) (ex : F.atlas.system.remaining α = ∅) :
    let r := ω + 1 + α
    #(jointOn V r (if Order.IsSuccLimit α then r else r + 1)) = ℵ₀ := by
  obtain ⟨H,sat,_,u,_⟩ := graph_of_extension f h l D old room 0
  have count := count_joint_on sat (u.isHeight ht)
  obtain ⟨r,s⟩ := u.ranks sat ht
  have k := (Unsigned.System.LinearLabels.exhausted_iff F.atlas.system _).mpr ex
  have no : ¬ Unsigned.System.Terminal.LowAt F.atlas.system α := by
    rintro ⟨x,hx,_⟩
    rw [ex] at hx
    exact hx
  simp only [s,r,ite_eq_right no,k,true_and] at count
  exact count

end
end VCSimpler.FO.FacePool.Levels
