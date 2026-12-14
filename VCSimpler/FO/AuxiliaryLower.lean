module

public import VCSimpler.FO.AuxiliaryGraphHeight
public import VCSimpler.FO.UnsignedChain
public import VCSimpler.FO.TriangleThinness

/-! # From labelled amalgamation and path realization to the lower bound

The two construction hypotheses are kept separate. Amalgamation is
only used for ordinary labelled blocks. The realization problem for
the auxiliary theory only involves unlabelled systems.
-/

@[expose] public section

namespace VCSimpler.FO

open FirstOrder FirstOrder.Language Ordinal Cardinal
open scoped Classical

namespace Unsigned.System.LinearLabels

open OrderMarkers

theorem w_toType (α : Ordinal.{0}) : w α.ToType = α := by
  let e : wfPart α.ToType ≃ α.ToType :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x,wellFounded_lt.apply x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let i : ((· < ·) : wfPart α.ToType → wfPart α.ToType → Prop) ≃r
      ((· < ·) : α.ToType → α.ToType → Prop) := ⟨e,Iff.rfl⟩
  exact i.ordinalType_congr.trans (type_toType α)

/-- It suffices to amalgamate blocks labelled by countable well-orders. -/
theorem realizes_ordinal {α : Ordinal.{0}} (h : α < ω₁) (ap : Amalgamation α.ToType) :
    ∃ s : System ℕ, s.IsHeight α := by
  have := (Cardinal.countable_Iio_of_lt_omega_one h).to_subtype
  let : Countable α.ToType :=
    Function.Injective.countable (Ordinal.ToType.mk (o := α)).symm.injective
  obtain ⟨s,a,g⟩ := exists_generic ap
  exact ⟨s,w_toType α ▸ g.isHeight⟩

end Unsigned.System.LinearLabels

namespace Auxiliary

open TriangleGraph (NatModel)
open Unsigned.System.LinearLabels

variable {α : Ordinal.{0}} {M : Type} [lang.Structure M]

/-- Reindex a graph presentation onto the standard countable carrier. -/
theorem HasHeight.on_nat [Countable M] (a : HasHeight M α) :
    ∃ G : NatModel graphTheory, GraphHeight G.graph α := by
  obtain ⟨G,g,h⟩ := a.present
  obtain ⟨H,⟨f⟩⟩ := graphTheory_on_nat G g
  exact ⟨H,h.map f g H.satisfies⟩

/-- Realization asks for a cofinal model and a marked path whose
surviving *unlabelled* system is isomorphic to the prescribed one. -/
def RealizesSystems : Prop :=
  ∀ s : Unsigned.System ℕ, ∃ (M : Type) (_ : Countable M) (_ : lang.Structure M)
    (l : Laws M) (c : l.order.Cofinal) (p : ℕ → M) (h : MarkedPath p),
      Nonempty (Unsigned.System.Iso (Survival.system (l := l) c h) s)

theorem RealizesSystems.graph (real : RealizesSystems)
    (s : Unsigned.System ℕ) (h : s.IsHeight α) :
    ∃ G : NatModel graphTheory, GraphHeight G.graph α := by
  obtain ⟨M,cnt,inst,l,c,p,hp,⟨i⟩⟩ := real s
  let := cnt
  let := inst
  exact HasHeight.on_nat (M := M) ⟨l,c,p,hp,(i.isHeight_iff _).mp h⟩

theorem graphTheory_realizes
    (amalgamate : ∀ α : Ordinal.{0}, α < ω₁ → Amalgamation α.ToType)
    (real : RealizesSystems) (α : Ordinal.{0}) (h : α < ω₁) :
    ∃ G : NatModel graphTheory, GraphHeight G.graph α := by
  obtain ⟨s,hs⟩ := realizes_ordinal h (amalgamate α h)
  exact real.graph s hs

/-- The height lower bound and the countable fibres suffice for the exact
spectrum. The agreement clause gives thinness in the graph language. -/
theorem graphTheory_spectrum
    (amalgamate : ∀ α : Ordinal.{0}, α < ω₁ → Amalgamation α.ToType)
    (real : RealizesSystems) (matching : CountingAndMatching) :
    #(NatModel.Types graphTheory) = ℵ₁ ∧
      ∀ P : Set (NatModel graphTheory), Perfect P → P.Nonempty →
        ∃ G ∈ P, ∃ H ∈ P, G ≠ H ∧ Nonempty (G.graph ≃g H.graph) :=
  ⟨(matching.spectrum (graphTheory_realizes amalgamate real)).1,
    fun _ => matching.perfect_pair⟩

end Auxiliary
end VCSimpler.FO
