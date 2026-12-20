module

public import VCSimpler.FO.ReadBound
import Mathlib.ModelTheory.Encoding

/-! # Coding finite tuples of centers at a prescribed deletion height

Enumerate one sufficiently late generated diagram. Its pointed formula
and the equalities between coordinates use only countably many codes.
For each top edge store the corresponding survivor's departure mark and
limiting entry. Equality of the codes then gives a terminally compatible
block match on the enumerated diagram.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LabelRead

open FirstOrder FirstOrder.Language Restriction Survival TauCeti Ordinal
open Unsigned.System Unsigned.System.LinearLabels Unsigned.System.LinearLabels.Copy
open scoped Classical ENat

namespace TupleCode

/-- Record the last path node, unused coordinates, equalities, and the
incidences of the named coordinates with the enumeration. -/
private abbrev Position (n k : ℕ) :=
  lang.Formula (Fin k) × Fin k × Set (Fin n) × Set (Fin n × Fin n) × Set (Fin n × Fin k)

private abbrev Value (α : Ordinal.{0}) := Mark α.ToType × ℕ∞

private abbrev Code (n : ℕ) (α : Ordinal.{0}) :=
  Σ k : ℕ, (ℕ × Position n k) × (Set (Fin k) → Value α)

open Cardinal in
private theorem card_code (n : ℕ) (α : Ordinal.{0}) : #(Code n α) ≤ max ℵ₀ α.card := by
  have : Countable lang.Symbols := by
    unfold Language.Symbols
    have : ∀ k, Countable (lang.Functions k) := fun _ => inferInstanceAs (Countable Empty)
    infer_instance
  let κ := max ℵ₀ α.card
  have inf : ℵ₀ ≤ κ := le_max_left _ _
  have label : #(Mark α.ToType) ≤ κ := by
    rw [Mark, mk_option, mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_toType]
    exact add_le_of_le inf (mul_le_of_le inf (le_max_right _ _) (mk_le_aleph0.trans inf))
      (one_le_aleph0.trans inf)
  have val : #(Value α) ≤ κ := by
    rw [Value, mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact mul_le_of_le inf label (mk_le_aleph0.trans inf)
  rw [Code, mk_sigma]
  calc
    _ ≤ Cardinal.sum (fun _ : ℕ => κ) := by
      apply sum_le_sum
      intro k
      rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_arrow,
        Cardinal.lift_id, Cardinal.lift_id]
      exact mul_le_of_le inf (mk_le_aleph0.trans inf)
        ((power_le_power_right val).trans (pow_le inf mk_lt_aleph0))
    _ = κ := by rw [sum_const', mk_nat, aleph0_mul_eq inf]

variable {M : Type} [lang.Structure M] {n i k : ℕ} {p : ℕ → M}
  {a b : Fin n → M}

private noncomputable def position (e : Fin k ≃ generated p i a) : Position n k :=
  ⟨(diagram (i+1) (Subtype.val ∘ e)).formula, e.symm ⟨p i,last_mem p i a⟩,
    {j | a j ∈ Exceptional.unused M}, {z | a z.1 = a z.2},
    {z | (e z.2).val = a z.1}⟩

/-- The match is fixed on the whole enumeration, including every
coordinate of every edge that can appear in the induced block. -/
private theorem match_position (e : Fin k ≃ generated p i a) (f : Fin k ≃ generated p i b)
    (eq : position e = position f) :
    ∃ m : Match p p i a b, ∀ j, m.map (e j) = (f j).val := by
  simp only [position, Prod.mk.injEq] at eq
  obtain ⟨formula,last,unused,pair,coord⟩ := eq
  have pass : (diagram (i+1) (Subtype.val ∘ e)).Matches (Subtype.val ∘ f) := by
    rw [← Diagram.realize_iff, formula, Diagram.realize_iff]
    exact diagram_matches _ _ (Subtype.val_injective.comp f.injective)
  refine ⟨⟨e.symm.trans f,?_,?_,?_,?_,?_⟩,?_⟩
  · have lift := pass.restrict e.symm.toEmbedding
    change (diagram (i+1) ((Subtype.val ∘ e) ∘ e.symm)).Matches
      ((Subtype.val ∘ f) ∘ e.symm) at lift
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at lift
    exact lift
  · rw [Equiv.trans_apply, last, Equiv.apply_symm_apply]
  · intro j hj
    let z : generated p i a := ⟨a j,coord_mem p i a j hj⟩
    exact (Set.ext_iff.mp coord (j,e.symm z)).mp
      (congrArg Subtype.val (e.apply_symm_apply z))
  · exact Set.ext_iff.mp unused
  · exact fun j l => Set.ext_iff.mp pair (j,l)
  · intro j
    change (f (e.symm (e j))).val = (f j).val
    rw [Equiv.symm_apply_apply]

variable [DecidableEq M] {A : Laws M} {α : Ordinal.{0}} {F H : Finset (Run p)}

/-- The positions of a run's edge in this enumeration. -/
private def indices (e : Fin k ≃ generated p i a) (r : Run p) : Set (Fin k) :=
  {j | (e j).val ∈ r.edge i}

/-- The default at a subset that is not an edge is never used for a
pair in the induced block match. -/
private noncomputable def values (L : Point A p → Value α)
    (e : Fin k ≃ generated p i a) (D : Set (Fin k)) : Value α :=
  if h : ∃ r : Run p, (r.edge i : Set M) ⊆ generated p i a ∧ indices e r = D
  then L (point A h.choose) else (none,0)

/-- At a suitable end every representative with the same positions
names the same point of the survivor system. -/
private theorem values_read (s : Suitable A p i a F) (L : Point A p → Value α)
    (e : Fin k ≃ generated p i a) (r : Run p)
    (hr : (r.edge i : Set M) ⊆ generated p i a) :
    values L e (indices e r) = L (point A r) := by
  have h : ∃ t : Run p, (t.edge i : Set M) ⊆ generated p i a ∧ indices e t = indices e r :=
    ⟨r,hr,rfl⟩
  rw [values, dite_eq_left h]
  apply congrArg L
  apply (s.point_iff h.choose_spec.1 hr).mpr
  ext x
  by_cases hx : x ∈ generated p i a
  · obtain ⟨j,hj⟩ := e.surjective ⟨x,hx⟩
    have eq := Set.ext_iff.mp h.choose_spec.2 j
    change (e j).val ∈ h.choose.edge i ↔ (e j).val ∈ r.edge i at eq
    rw [hj] at eq
    exact eq
  · exact iff_of_false (fun ht => hx (h.choose_spec.1 ht)) (fun ht => hx (hr ht))

private theorem values_agree (s : Suitable A p i a F) (t : Suitable A p i b H)
    (L : Point A p → Value α) (e : Fin k ≃ generated p i a) (f : Fin k ≃ generated p i b)
    (m : Match p p i a b) (along : ∀ j, m.map (e j) = (f j).val)
    (eq : values L e = values L f) {x y : Point A p} (rel : m.Rel A A x y) :
    L y = L x := by
  obtain ⟨r,u,rfl,rfl,link⟩ := rel
  have same : indices e r = indices f u := by
    ext j
    change (e j).val ∈ r.edge i ↔ (f j).val ∈ u.edge i
    rw [← along]
    exact link.mem (e j)
  rw [← values_read t L f u link.right, ← values_read s L e r link.left, same, eq]

/-- A code remembers a single suitable level and the data read on that
level. The witnesses below are not themselves fields of the code. -/
private def Encodes (A : Laws M) (p : ℕ → M) (L : Point A p → Value α)
    (a : Fin n → M) (q : Code n α) : Prop :=
  ∃ F : Finset (Run p), Suitable A p q.2.1.1 a F ∧ OrderBound A p q.2.1.1 a ∧
    ∃ e : Fin q.1 ≃ generated p q.2.1.1 a, position e = q.2.1.2 ∧ values L e = q.2.2

variable [DecidableEq (Point A p)] {c : A.order.Cofinal} {hp : MarkedPath p}

private theorem exists_code (c : A.order.Cofinal) (hp : MarkedPath p)
    (L : Point A p → Value α) (a : Fin n → M) : ∃ q, Encodes A p L a q := by
  obtain ⟨F,_,i,h⟩ := eventually_suitable_orderBound (A := A) c hp a
  obtain ⟨s,bound⟩ := h i le_rfl
  let _ := (generated_finite A p i a).fintype
  let e := (Fintype.equivFin (generated p i a)).symm
  exact ⟨⟨_,(i,position e),values L e⟩,F,s,bound,e,rfl,rfl⟩

private noncomputable def terminalValue {X : Type} [DecidableEq X] (S : Unsigned.System X)
    (α : Ordinal.{0}) (x : X) : Value α :=
  (marks S α x,S.b (S.remaining α) x)

variable [Infinite (Point A p)]

private theorem same_code (height : (system (l := A) c hp).IsHeight α) {q : Code n α}
    (ha : Encodes A p (terminalValue (system c hp) α) a q)
    (hb : Encodes A p (terminalValue (system c hp) α) b q) :
    ∀ ξ : Ordinal.{0}, BFEquiv (L := lang) ξ n a b := by
  let L := terminalValue (system (l := A) c hp) α
  obtain ⟨F,s,bound,e,pe,ve⟩ := ha
  obtain ⟨H,t,_,f,pf,vf⟩ := hb
  obtain ⟨m,along⟩ := match_position e f (pe.trans pf.symm)
  obtain ⟨d,ind⟩ := m.exists_induced s t c c hp hp
  have lab (j) : L (d.right j) = L (d.left j) :=
    values_agree s t L e f m along (ve.trans vf.symm) ((ind _ _).mp ⟨j,rfl,rfl⟩)
  exact allowed_all height s t bound ⟨m,ind⟩
    (Terminal.compatible_of_row height height rfl Iff.rfl
      (fun j => congrArg Prod.fst (lab j)) (fun j _ => congrArg Prod.snd (lab j)))

open Cardinal in
/-- One small code for each auxiliary tuple, uniformly over all depths. -/
theorem exists_tuple_code (height : (system (l := A) c hp).IsHeight α) (n : ℕ) :
    ∃ (Q : Type) (f : (Fin n → M) → Q), #Q ≤ max ℵ₀ α.card ∧
      ∀ a b, f a = f b → ∀ ξ : Ordinal.{0}, BFEquiv (L := lang) ξ n a b := by
  choose f hf using exists_code c hp (terminalValue (system (l := A) c hp) α) (n := n)
  refine ⟨_,f,card_code n α,fun a b eq => ?_⟩
  exact same_code height (hf a) (eq.symm ▸ hf b)

end TupleCode

end VCSimpler.FO.Auxiliary.LabelRead

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder Cardinal Ordinal TauCeti Auxiliary Survival CutLift
open scoped Classical TriangleGraph

attribute [local instance] LabelRead.decoded LabelRead.centerDec

/-- At each finite arity, the center tuples have at most the height
cardinality enlarged to ℵ₀ many back-and-forth classes. -/
theorem center_tuple_code {V : Type} {G : SimpleGraph V} {α : Ordinal.{0}}
    (h : InfiniteSystemAt G α) (n : ℕ) :
    letI := T2.decode Auxiliary.lang G
    ∃ (Q : Type) (f : (Fin n → Center G) → Q), #Q ≤ max ℵ₀ α.card ∧
      ∀ a b, f a = f b → ∀ ξ : Ordinal.{0}, BFEquiv (L := Auxiliary.lang) ξ n a b := by
  obtain ⟨A,c,p,hp,inf,ht⟩ := h
  let _ : Infinite (Point (M := Center G) A p) := inf
  exact LabelRead.TupleCode.exists_tuple_code ht n

end VCSimpler.FO.TriangleGraph.Wide
