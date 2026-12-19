module

public import VCSimpler.FO.TrianglePositive
import Mathlib.Basic.Finite.Prod
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.AtTopBot.Finset

/-! # Compactness for pointed positive diagrams

A finite piece specifies only edges and equations for named entries.
Indexing by finite sets of vertices and finite sets of parameters also
handles tuples with infinitely many coordinates.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Positive

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure HubFormulas Filter

variable {α M N : Type} [lang.Structure M] [lang.Structure N]

def Adjacent (x y : M) : Prop := RelMap HubFormulas.adj ![x,y]

def PreservesEdges (f : M → N) : Prop :=
  ∀ x y, Adjacent x y → Adjacent (f x) (f y)

/-- Inclusion of the existential positive types of two pointed structures. -/
def Included (a : α → M) (b : α → N) : Prop :=
  ∀ ψ : lang.Formula α, IsExistentialPositive ψ → ψ.Realize a → ψ.Realize b

variable {a : α → M} {b : α → N}

/-- Realize the positive diagram of a finite set, prescribing any
finite selection of tuple entries, including repeated entries. -/
theorem Included.finite_map [Nonempty N] (inc : Included a b)
    (D : Finset M) (I : Finset α) :
    ∃ f : M → N, (∀ i ∈ I, f (a i) = b i) ∧
      ∀ x ∈ D, ∀ y ∈ D, Adjacent x y → Adjacent (f x) (f y) := by
  classical
  let X := D ∪ I.image a
  let root : I → X := fun i =>
    ⟨a i,Finset.mem_union_right _ (Finset.mem_image_of_mem a i.property)⟩
  let E := {e : X × X // Adjacent e.1.val e.2.val}
  let m : lang.Formula (α ⊕ X) :=
    (Formula.iInf fun i : I => HubFormulas.eq (.inr (root i)) (.inl i.val)) ⊓
      Formula.iInf fun e : E => edge (.inr e.val.1) (.inr e.val.2)
  have pos : IsPositiveMatrix m :=
    .inf (.iInf fun _ => .equal _ _) (.iInf fun _ => .edge _ _)
  have truth : (Formula.iExs X m).Realize a := by
    refine Formula.realize_iExs.mpr ⟨Subtype.val,?_⟩
    simp only [m,Formula.realize_inf,Formula.realize_iInf,HubFormulas.eq,
      Formula.realize_equal,edge,Formula.realize_rel₂,Term.realize_var,Sum.elim_inr,Sum.elim_inl]
    exact ⟨fun _ => rfl,fun e => e.property⟩
  obtain ⟨w,hw⟩ := Formula.realize_iExs.mp (inc _ ⟨X,_,m,pos,rfl⟩ truth)
  simp only [m,Formula.realize_inf,Formula.realize_iInf,HubFormulas.eq,
    Formula.realize_equal,edge,Formula.realize_rel₂,Term.realize_var,Sum.elim_inr,Sum.elim_inl] at hw
  let f : M → N := fun x => if h : x ∈ X then w ⟨x,h⟩ else Classical.arbitrary N
  have atX (x : X) : f x.val = w x := by simp [f,x.property]
  refine ⟨f,fun i hi => (atX (root ⟨i,hi⟩)).trans (hw.1 ⟨i,hi⟩),?_⟩
  intro x hx y hy adj
  let u : X := ⟨x,Finset.mem_union_left _ hx⟩
  let v : X := ⟨y,Finset.mem_union_left _ hy⟩
  change Adjacent (f u.val) (f v.val)
  rw [atX,atX]
  exact hw.2 ⟨(u,v),adj⟩

/-- The target embeds elementarily in its ultrapower. The homomorphism
from the source agrees with that embedding on every named coordinate. -/
theorem Included.extension [Nonempty N] (inc : Included a b)
    {T : lang.Theory} (sat : N ⊨ T) :
    ∃ P : Theory.ModelType.{0,0,0} T, ∃ (f : M → P) (g : N ↪ₑ[lang] P),
      PreservesEdges f ∧ f ∘ a = g ∘ b := by
  classical
  let J := Finset M × Finset α
  choose F names edges using fun s : J => inc.finite_map s.1 s.2
  let u := Ultrafilter.of (atTop : Filter J)
  let P := (u : Filter J).Product (fun _ => N)
  let pt (x : J → N) : P := (↑x : (u : Filter J).Product (fun _ => N))
  let g : N ↪ₑ[lang] P := {
    toFun := fun y => pt (fun _ => y)
    map_formula' := fun _ φ v =>
      (Ultraproduct.realize_formula_cast (M := fun _ => N) (u := u) φ
        (fun i _ => v i)).trans eventually_const }
  have : P ⊨ T := (g.theory_model_iff T).mp sat
  let f : M → P := fun x => pt (fun s => F s x)
  have ge (s : J) : ∀ᶠ t in (u : Filter J), s ≤ t :=
    (eventually_ge_atTop s).filter_mono (Ultrafilter.of_le _)
  have mem (x : M) : ∀ᶠ s in (u : Filter J), x ∈ s.1 :=
    (ge ({x},∅)).mono fun _ hs => hs.1 (Finset.mem_singleton_self _)
  have hom : PreservesEdges f := by
    intro x y h
    have los := Ultraproduct.realize_formula_cast (M := fun _ => N) (u := u)
      (edge (0 : Fin 2) 1) (fun i s => F s (![x,y] i))
    simp only [edge,Formula.realize_rel₂,Term.realize_var,Matrix.cons_val_zero,
      Matrix.cons_val_one] at los
    exact los.mpr (((mem x).and (mem y)).mono fun s hs => edges s x hs.1 y hs.2 h)
  have agree : f ∘ a = g ∘ b := by
    funext i
    apply Quotient.sound
    exact (ge (∅,{i})).mono fun s hs => names s i (hs.2 (Finset.mem_singleton_self _))
  exact ⟨Theory.ModelType.of T P,f,g,hom,agree⟩

/-- Semantic hypothesis on the theory, expressed on its original
adjacency structures so that it applies to the ultrapower too. -/
def ElementaryHoms (T : lang.Theory) : Prop :=
  ∀ (M N : Type) [lang.Structure M] [lang.Structure N], M ⊨ T → N ⊨ T →
    ∀ f : M → N, PreservesEdges f → ∃ e : M ↪ₑ[lang] N, ∀ x, e x = f x

theorem Included.agree [Nonempty N] {T : lang.Theory} (inc : Included a b)
    (core : ElementaryHoms T) (h : M ⊨ T) (k : N ⊨ T) (φ : lang.Formula α) :
    φ.Realize a ↔ φ.Realize b := by
  obtain ⟨P,f,g,hf,eq⟩ := inc.extension k
  obtain ⟨e,he⟩ := core M P h P.is_model f hf
  have same : e ∘ a = g ∘ b := (congrArg (· ∘ a) (funext he)).trans eq
  rw [← e.map_formula φ a, same, g.map_formula]

end VCSimpler.FO.TriangleGraph.Positive
