module

public import VCSimpler.FO.ReadCut
public import VCSimpler.FO.InitialCutOrder
public import VCSimpler.FO.AuxiliaryExactCutIso

/-! # Lifting a survivor isomorphism over a generated diagram -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LabelRead

open FirstOrder FirstOrder.Language Survival Unsigned.System CutLift.Concrete

variable {M N α : Type} [lang.Structure M] [lang.Structure N]
  [Countable M] [Countable N] [DecidableEq M] [DecidableEq N]
  {A : Laws M} {B : Laws N} {p : ℕ → M} {q : ℕ → N}
  [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {co : A.order.Cofinal} {co' : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}

/-- A prescribed survivor isomorphism lifts over the entire matched diagram
and all tuple coordinates, including the unused ones. -/
theorem Match.Induces.lift_over [Finite α] {i : ℕ} {a : α → M} {b : α → N}
    {F : Finset (Run p)} {G : Finset (Run q)} {m : Match p q i a b}
    {d : BlockMatch (system co hp) (system co' hq)} {e : ThresholdIso A.order B.order}
    (h : m.Induces d) (s : Suitable A p i a F) (t : Suitable B q i b G)
    (exc : Exceptional.Match A B e i (generated p i a) m.map)
    (u : ↥(Exceptional.unused M) ≃ ↥(Exceptional.unused N))
    (φ : Iso (system co hp) (system co' hq)) (along : CutLift.Along φ d) :
    ∃ f : M ≃[lang] N, f ∘ a = b ∧ (∀ x : generated p i a, f x = m.map x) ∧
      (∀ x : OrderPoint M, f x = (e.toEquiv x).val) ∧ f ∘ p = q ∧
      ∀ (r : Run p) (z : Run q), φ (point A r) = point B z ↔
        ∃ j, Transport.mapSet f (r.edge j) = z.edge j := by
  obtain ⟨C,block,_,_,rel⟩ := h.cut_exact s t exc
  obtain ⟨v,free⟩ := m.unused_equiv u
  have ok : CutLift.Along φ C.view.block := by rwa [block]
  obtain ⟨f,old,unused,ord,path,runs⟩ := CutLift.Concrete.lift_over φ C.view
    (e := e) ⟨C,rfl⟩ ok v
  have agrees (x : generated p i a) : f x = m.map x :=
    old _ _ ((rel _ _).mpr ⟨x.property,rfl⟩)
  refine ⟨f,funext fun j => ?_,agrees,ord,path,runs⟩
  by_cases hj : a j ∈ Exceptional.unused M
  · exact (unused ⟨a j,hj⟩).trans (free j hj)
  · exact (agrees ⟨a j,coord_mem p i a j hj⟩).trans (m.coord j hj)

/-- The lifting implication used by the upper rank bounds. The order bound
is needed only on the source, and the survivor system may be finite. -/
theorem lift_allowed {n : ℕ} {a b : Fin n → M} {i : ℕ} {F H : Finset (Run p)}
    {d : BlockMatch (system co hp) (system co hp)}
    (s : Suitable A p i a F) (t : Suitable A p i b H) (low : OrderBound A p i a)
    (ok : Allowed p p i a b d)
    (ext : ∃ φ : Iso (system co hp) (system co hp), ∀ x y, d.rel x y → φ x = y) :
    ∃ f : M ≃[lang] M, f ∘ a = b := by
  obtain ⟨m,h⟩ := ok
  obtain ⟨e,exc⟩ := m.exceptional hp hp s low
  obtain ⟨φ,along⟩ := ext
  obtain ⟨f,pairs,_⟩ := h.lift_over s t exc (Equiv.refl _) φ (fun _ _ => along _ _)
  exact ⟨f,pairs⟩

end VCSimpler.FO.Auxiliary.LabelRead
