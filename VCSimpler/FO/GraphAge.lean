module

public import VCSimpler.FO.TriangleSimple
public import VCSimpler.FO.WeakRefinement

/-! # Induced finite graphs over a fixed tuple

Embeddings preserve nonedges. Two extensions are compatible over the
named tuple precisely when their existential diagrams share a type.
-/

@[expose] public section

namespace VCSimpler.FO.GraphAge

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure HubFormulas

variable {α : Type}

/-- The labels in α name only the original base. -/
structure Diagram (α : Type) where
  n : ℕ
  graph : SimpleGraph (Fin n)
  root : α ↪ Fin n

namespace Diagram

def Extends (d e : Diagram α) : Prop :=
  ∃ f : Fin d.n ↪ Fin e.n, (∀ x, f (d.root x) = e.root x) ∧
    ∀ i j, e.graph.Adj (f i) (f j) ↔ d.graph.Adj i j

instance : Preorder (Diagram α) where
  le := Extends
  le_refl d := ⟨Function.Embedding.refl _,fun _ => rfl, fun _ _ => Iff.rfl⟩
  le_trans _ _ _ h k := by
    obtain ⟨f,hf,ef⟩ := h
    obtain ⟨g,hg,eg⟩ := k
    exact ⟨f.trans g, fun x => (congrArg g (hf x)).trans (hg x),
      fun i j => (eg _ _).trans (ef i j)⟩

variable {M : Type} [lang.Structure M]

def Occurs (d : Diagram α) (x : α → M) : Prop :=
  ∃ f : Fin d.n ↪ M, (∀ i, f (d.root i) = x i) ∧
    ∀ i j, RelMap HubFormulas.adj ![f i, f j] ↔ d.graph.Adj i j

theorem Occurs.restrict {d e : Diagram α} {x : α → M} (h : e.Occurs x) (sub : d ≤ e) :
    d.Occurs x := by
  obtain ⟨f,hf,ef⟩ := sub
  obtain ⟨g,hg,eg⟩ := h
  exact ⟨f.trans g, fun i => (congrArg g (hf i)).trans (hg i),
    fun i j => (eg _ _).trans (ef i j)⟩

variable [Finite α]

open scoped Classical in
noncomputable def sign (p : Prop) {β : Type} (φ : lang.Formula β) :=
  if p then φ else φ.not

theorem realize_sign (p : Prop) {β : Type} (φ : lang.Formula β) (w : β → M) :
    (sign p φ).Realize w ↔ (φ.Realize w ↔ p) := by
  by_cases h : p <;> simp [sign,h]

noncomputable def formula (d : Diagram α) : lang.Formula α :=
  Formula.iExs (Fin d.n)
    ((Formula.iInf fun i => HubFormulas.eq (.inr (d.root i)) (.inl i)) ⊓
      Formula.iInf fun i => Formula.iInf fun j =>
        (sign (i = j) (HubFormulas.eq (.inr i) (.inr j)) ⊓
          sign (d.graph.Adj i j) (edge (.inr i) (.inr j))))

theorem realize_formula (d : Diagram α) (x : α → M) :
    d.formula.Realize x ↔ d.Occurs x := by
  simp only [formula, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
    realize_sign, HubFormulas.eq, edge, Formula.realize_equal, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl]
  constructor
  · rintro ⟨f, hf, ef⟩
    exact ⟨⟨f, fun i j => (ef i j).1.mp⟩, hf, fun i j => (ef i j).2⟩
  · rintro ⟨f,hf,ef⟩
    exact ⟨f,hf,fun i j => ⟨f.injective.eq_iff,ef i j⟩⟩

variable (T : lang.Theory)

noncomputable def types (d : Diagram α) : Set (T.CompleteType α) :=
  T.typesWith (Formula.equivSentence d.formula)

theorem types_closed (d : Diagram α) : IsClosed (d.types T) :=
  _root_.CompleteType.isClosed_typesWith _

theorem mem_types (d : Diagram α) [Nonempty M] [M ⊨ T] (x : α → M) :
    T.typeOf x ∈ d.types T ↔ d.Occurs x :=
  by rw [types, Theory.CompleteType.mem_typesWith_iff,
    Theory.CompleteType.formula_mem_typeOf, realize_formula]

theorem types_anti : Antitone (types (α := α) T) := by
  intro d e sub p
  obtain ⟨M,x,rfl⟩ := T.exists_modelType_is_realized_in p
  exact fun h => (mem_types T d x).mpr (((mem_types T e x).mp h).restrict sub)

/-- Diagrams in the age, with an embedding of the fixed base. -/
abbrev Age (α : Type) [Finite α] := {d : Diagram α // (d.types T).Nonempty}

/-- An ambient model suffices. The union of the two finite images
induces the desired finite amalgam. -/
def Compatible (d e : Diagram α) : Prop :=
  ∃ M : T.ModelType, ∃ x : α → M, d.Occurs x ∧ e.Occurs x

theorem compatible_iff (d e : Diagram α) :
    Compatible T d e ↔ (d.types T ∩ e.types T).Nonempty := by
  constructor
  · rintro ⟨M,x,hd,he⟩
    exact ⟨T.typeOf x, (mem_types T d x).mpr hd, (mem_types T e x).mpr he⟩
  · rintro ⟨p,hp,hq⟩
    obtain ⟨M,x,rfl⟩ := T.exists_modelType_is_realized_in p
    exact ⟨M,x,(mem_types T d x).mp hp,(mem_types T e x).mp hq⟩

/-- Weak amalgamation over any prescribed finite tuple. The larger graph
b is required in both extensions, but the common copy need only agree
on the originally named vertices α. -/
theorem weak_amalgamation [Countable (T.CompleteType α)] (d : Age T α) :
    ∃ b : Age T α, d ≤ b ∧ ∀ c e : Age T α, b ≤ c → b ≤ e → Compatible T c.val e.val := by
  obtain ⟨b,db,h⟩ := weak_refinement (fun a : Age T α => types T a.val)
    (fun a => types_closed T a.val) (fun a => a.property)
    (fun _ _ le => types_anti T le) d
  exact ⟨b, db, fun c e hc he => (compatible_iff T c.val e.val).mpr (h c e hc he)⟩

end Diagram
end VCSimpler.FO.GraphAge
