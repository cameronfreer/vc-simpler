module

public import VCSimpler.FO.AuxiliaryCutLiftConcrete
public import VCSimpler.FO.AuxiliaryStableMatchDiagram

/-! # The initial diagram of a continued cut -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.CutLift.Concrete

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Survival Restriction FiniteClosure

variable {M N : Type} [lang.Structure M] [lang.Structure N] [DecidableEq M] [DecidableEq N]
  {A : Laws M} {B : Laws N} {p : ℕ → M} {q : ℕ → N}
  [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {c : A.order.Cofinal} {d : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {e : ThresholdIso A.order B.order}

/-- At the old height only the old cut and the added order values can
occur in true tuples. The enlarged domain need not itself be closed. -/
theorem Cut.base (C : Cut A B c d hp hq e) {D : Set M} (fin : D.Finite)
    (m : D → N) (inj : Function.Injective m) (sub : C.dom ⊆ D)
    (old : ∀ x : D, ∀ h : x.val ∈ C.dom, m x = C.map ⟨x.val,h⟩)
    (orders : ∀ x : D, ∀ h : InOrder x.val, m x = (e.toEquiv ⟨x.val,h⟩).val)
    (high : ∀ x : D, x.val ∉ C.dom → ¬ InOrder x.val →
      ¬ Retained (C.height+1) x.val ∧ ¬ Retained (C.height+1) (m x)) :
    (diagram (C.height+1) (Subtype.val : D → M)).Matches m := by
  classical
  let S := {x | x ∈ D ∧ (x ∈ C.dom ∨ InOrder x)}
  have finite : S.Finite := fin.subset fun _ hx => hx.1
  have keep : ∀ x ∈ S, Retained (C.height+1) x := by
    intro x hx
    exact hx.2.elim (C.left.keep x) Or.inl
  have inc := subset_carrier (C.height+1) S
  have root : C.dom ⊆ carrier (C.height+1) S :=
    fun _ hx => inc ⟨sub hx,.inl hx⟩
  obtain ⟨g,mg,ag⟩ := C.matched.add_orders (carrier_finite A.toLocalLaws _ finite) root
    (carrier_closed A.toLocalLaws _ S) (carrier_retained A.toLocalLaws keep)
  refine ⟨inj,?_⟩
  rintro ⟨s,hs⟩ a
  change RelMap s.2 (m ∘ a) ↔ RelMap s.2 (Subtype.val ∘ a)
  by_cases all : ∀ j, (a j).val ∈ S
  · let R := {x | x ∈ carrier (C.height+1) S ∧ (x ∈ C.dom ∨ InOrder x)}
    let b : Fin s.1 → R := fun j => ⟨(a j).val,inc (all j),(all j).2⟩
    have eq : m ∘ a = g ∘ b := by
      funext j
      rcases (all j).2 with r | o
      · exact (old (a j) r).trans (ag ⟨_,r⟩).symm
      · exact (orders (a j) o).trans (mg.orders (b j) o).symm
    rw [eq]
    exact mg.matched.2 ⟨s,hs⟩ b
  · obtain ⟨j,hj⟩ := not_forall.mp all
    have out := high (a j) (fun h => hj ⟨(a j).property,.inl h⟩)
      (fun h => hj ⟨(a j).property,.inr h⟩)
    have le := ((mem_unmarkedSymbols (C.height+1) s).mp hs).1
    exact iff_of_false (fun h => out.2 (FiniteIso.retained_of_rel B s.2 le _ h j))
      (fun h => out.1 (FiniteIso.retained_of_rel A s.2 le _ h j))

end VCSimpler.FO.Auxiliary.CutLift.Concrete
