module

public import VCSimpler.FO.TriangleInterpretation

/-! # The finite condition on a new test in the triangle extension scheme -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Scheme

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure HubFormulas TestIndices

variable (L : Language.{0,0}) [∀ n, Countable (L.Relations n)]

/-- A test size specifies at most one literal. -/
local instance (k : ℕ) : Subsingleton {a : Atom L // a.size = k} :=
  ⟨fun a b => Subtype.ext (Atom.size_injective L (a.property.trans b.property.symm))⟩

/-- Unused sizes impose the empty conjunction. The first positions of a test
give the arguments of the designated relation in order of first occurrence. -/
noncomputable def allow (k : ℕ) : lang.Formula (Fin k) :=
  Formula.iInf fun a : {a : Atom L // a.size = k} =>
    let ix := Fin.castLE (a.val.arity_le_size.trans_eq a.property) ∘ a.val.slots
    let R := Formula.relabel ix (T2.literal a.val.symbol true)
    if a.val.sign then R else R.not

def answers {V : Type} (G : SimpleGraph V) : Tests V := fun k c =>
  letI := model G
  (allow L k).Realize c

variable {L} {V X : Type} [L.Structure X] {G : SimpleGraph V} {u : X → V}

theorem on_tuple
    (atom : ∀ {n} (R : L.Relations n) (x : Fin n → X),
      letI := model G
      (T2.literal R true).Realize (u ∘ x) ↔ RelMap R x)
    (k) (c : Fin k → X) :
    answers L G k (u ∘ c) ↔ reports L X k c := by
  let := model G
  unfold answers allow reports
  rw [Formula.realize_iInf, Subtype.forall]
  refine forall_congr' fun a => forall_congr' fun h => ?_
  have ha := atom a.symbol (a.pattern.expand (c ∘ Fin.castLE (a.arity_le_size.trans_eq h)))
  dsimp only
  split
  · rename_i e
    rw [Formula.realize_relabel]
    exact ha.trans ⟨fun r => iff_of_true r e, fun h => h.mpr e⟩
  · rename_i e
    rw [Formula.realize_not, Formula.realize_relabel]
    exact (not_congr ha).trans ⟨fun r => iff_of_false r e, fun h => mt h.mp e⟩

theorem on_owners (inj : Function.Injective u) (own : ∀ a, Owner G a ↔ ∃ x, a = u x)
    (atom : ∀ {n} (R : L.Relations n) (x : Fin n → X),
      letI := model G
      (T2.literal R true).Realize (u ∘ x) ↔ RelMap R x)
    (k) (c : Fin k → V) (oc : ∀ i, Owner G (c i)) :
    answers L G k c ↔ onCenters u (reports L X) k c := by
  choose d hd using fun i => (own _).mp (oc i)
  rw [show c = u ∘ d from funext hd, onCenters_iff inj]
  exact on_tuple atom k d

end VCSimpler.FO.TriangleGraph.Scheme
