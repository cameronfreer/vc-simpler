module

public import VCSimpler.FO.TrianglePresentation
public import VCSimpler.FO.TestIndices

/-! # Coding a countable relational structure by its triangles

Both signs of each relation have their own tests. Consequently induced
graph embeddings preserve false as well as true relation instances.
The same construction works for tuples with repetitions and for nullary
relations.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure HubFormulas TestIndices

variable {X Y V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {u : X → V} {v : Y → W}

variable (L : Language.{0,0}) [∀ n, Encodable (L.Relations n)]

/-- At unused lengths all patterns are allowed. -/
def reports (X : Type) [L.Structure X] : Tests X := fun k c =>
  ∀ a : Atom L, ∀ h : a.size = k,
    RelMap a.symbol (a.pattern.expand (c ∘ Fin.castLE (a.arity_le_size.trans_eq h))) ↔
      a.sign = true

variable {L} [L.Structure X] [L.Structure Y]

theorem reports_at (a : Atom L) (c : Fin a.size → X) :
    reports L X a.size c ↔
      (RelMap a.symbol (a.pattern.expand (c ∘ Fin.castLE a.arity_le_size)) ↔ a.sign = true) := by
  refine ⟨fun h => h a rfl, ?_⟩
  intro ok b eq
  obtain rfl := Atom.size_injective L eq
  exact ok

theorem reports_equiv (e : X ≃[L] Y) (k) (c : Fin k → X) :
    reports L X k c ↔ reports L Y k (e ∘ c) := by
  have step (a : Atom L) (h : a.size = k) :=
    e.map_rel a.symbol (a.pattern.expand (c ∘ Fin.castLE (a.arity_le_size.trans_eq h)))
  exact ⟨fun x a h => (step a h).trans (x a h),fun y a h => (step a h).symm.trans (y a h)⟩

namespace Presents

variable (p : Presents G u (reports L X)) (q : Presents H v (reports L Y))
include p

theorem read_atom [Infinite X] (a : Atom L) (b : Fin a.arity → X) (inj : Function.Injective b) :
    letI := model G
    (test a.arity_le_size).Realize (u ∘ b) ↔
      (RelMap a.symbol (a.pattern.expand b) ↔ a.sign = true) :=
  p.read a.six_le_size a.arity_le_size
    (fun d => RelMap a.symbol (a.pattern.expand d) ↔ a.sign = true) (reports_at a) b inj

theorem read_tuple [Infinite X] {n} (R : L.Relations n) (s : Bool) (x : Fin n → X) :
    letI := model G
    (test (Atom.ofTuple R s x).arity_le_size).Realize (u ∘ arguments x) ↔
      (RelMap R x ↔ s = true) := by
  let := model G
  refine (p.read_atom (Atom.ofTuple R s x) (arguments x) (arguments_injective x)).trans ?_
  change (RelMap R ((pattern x).expand (arguments x)) ↔ s = true) ↔ _
  rw [reconstruct]

include q

theorem lift_structure [Countable V] [Countable W] (e : X ≃[L] Y) :
    ∃ F : G ≃g H, ∀ x, F (u x) = v (e x) :=
  p.lift q e.toEquiv fun k _ c _ => reports_equiv e k c

variable [Infinite X] [Infinite Y]

private theorem transfer (F : G ↪g H) (f : X ↪ Y) (hf : F ∘ u = v ∘ f)
    {n} (R : L.Relations n) (x : Fin n → X) (s : Bool) (h : RelMap R x ↔ s = true) :
    RelMap R (f ∘ x) ↔ s = true := by
  let a := Atom.ofTuple R s x
  let := model G
  let := model H
  have src := (p.read_tuple R s x).mpr h
  obtain ⟨c,b,d,pat,init⟩ := (realize_test G _ a.arity_le_size).mp src
  have dst := q.read_atom a (f ∘ arguments x) (f.injective.comp (arguments_injective x))
  have ok := dst.mp ((realize_test H _ a.arity_le_size).mpr
    ⟨_,_,_,pat.map F,fun i => (congrArg F (init i)).trans (congrFun hf (arguments x i))⟩)
  change RelMap R (f ∘ (pattern x).expand (arguments x)) ↔ s = true at ok
  rwa [reconstruct] at ok

theorem descend_structure [L.IsRelational] (F : G ↪g H) :
    ∃ f : X ↪[L] Y, F ∘ u = v ∘ f := by
  obtain ⟨f,h,_⟩ := p.descend q F
  refine ⟨{ toEmbedding := f, map_fun' := fun {_} t => isEmptyElim t,
            map_rel' := ?_ },h⟩
  intro n R x
  change RelMap R (f ∘ x) ↔ RelMap R x
  by_cases hx : RelMap R x
  · exact (p.transfer q F f h R x true (iff_of_true hx rfl)).trans (iff_of_true rfl hx)
  · exact (p.transfer q F f h R x false (iff_of_false hx Bool.false_ne_true)).trans
      (iff_of_false Bool.false_ne_true hx)

/-- No extra choices of tips give new isomorphism types. -/
theorem structure_iff [Countable V] [Countable W] [L.IsRelational] :
    Nonempty (G ≃g H) ↔ Nonempty (X ≃[L] Y) := by
  constructor
  · rintro ⟨F⟩
    obtain ⟨f,h⟩ := p.descend_structure q F.toEmbedding
    have sur : Function.Surjective f := by
      intro y
      obtain ⟨x,hx⟩ := (p.owner _).mp ((q.owns y).map F.symm.toEmbedding)
      refine ⟨x,q.inj ?_⟩
      exact (congrFun h x).symm.trans ((congrArg F hx.symm).trans (F.apply_symm_apply _))
    exact ⟨{ toEquiv := Equiv.ofBijective f ⟨f.injective,sur⟩
             map_fun' := f.map_fun'
             map_rel' := f.map_rel' }⟩
  · rintro ⟨e⟩
    exact ⟨(p.lift_structure q e).choose⟩

end Presents

end VCSimpler.FO.TriangleGraph
