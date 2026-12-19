module

public import VCSimpler.FO.FaceRouteData

/-! # Descent to the seed and preservation under one-point extensions -/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels
open Finset Unsigned Auxiliary Auxiliary.Survival FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section

variable {M : Type} [lang.Structure M] [DecidableEq M]

/-- At a level minimizing the largest birth ordinal, every vertex of the
edge belongs to the seed. Otherwise the next maximum would be smaller. -/
theorem Descends.hit {p : ℕ → M} {U : Set M} {d : M → Ordinal.{0}}
    (D : Descends p U d) (r : Auxiliary.Survival.Run p) :
    ∃ i, (r.edge i : Set M) ⊆ U := by
  have ne (i : ℕ) : (r.edge i).Nonempty := by
    obtain ⟨a,_,_,eq,_⟩ := r.follows i (Nat.zero_le _)
    rw [← eq]
    let j : Fin (width (i+1)) := ⟨0,Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)⟩
    exact ⟨a j,mem_image_of_mem a (mem_univ j)⟩
  choose m hm mx using fun i => (r.edge i).exists_max_image d (ne i)
  obtain ⟨_,⟨i,rfl⟩,least⟩ := wellFounded_lt.has_min
    (Set.range (fun i => d (m i))) ⟨_,0,rfl⟩
  refine ⟨i,?_⟩
  by_contra out
  obtain ⟨x,hx,lt⟩ := D i _ _ (r.follows i (Nat.zero_le _)) out _ (hm (i+1))
  exact least _ ⟨i+1,rfl⟩ (lt.trans_le (mx i x hx))

variable {A : Type} [lang.Structure A]

section Reflection
omit [DecidableEq M]

private theorem on_unary (f : A ↪[lang] M) (s : lang.Relations 1) (x : A) :
    Structure.RelMap s ![f x] ↔ Structure.RelMap s ![x] := by
  have eq : f ∘ ![x] = ![f x] := by funext i; fin_cases i; rfl
  rw [← eq,f.map_rel]

private theorem on_formula (f : A ↪[lang] M) {φ : lang.Formula A} (qf : φ.IsQF) :
    φ.Realize f ↔ φ.Realize id := by
  have eq := qf.realize_embedding f (v := id) (xs := default)
  rw [Formula.boundedFormula_realize_eq_realize,Formula.boundedFormula_realize_eq_realize] at eq
  exact eq

/-- Totality supplies an old output, possibly the repeated node. Uniqueness
up to permutation then forces the specified defined output to lift. -/
private theorem pull_defined (f : A ↪[lang] M) (oa : OrderLaws A) (om : OrderLaws M)
    {n : ℕ} [NeZero n] (ma : MapLaws n A) (mm : MapLaws n M)
    {z : A} {a : Fin (width n) → A} {b : Fin (width (n+1)) → M}
    (mv : DefinedTransfer n (f z) (f ∘ a) b) :
    ∃ c, DefinedTransfer n z a c ∧ f ∘ c = b := by
  obtain ⟨t,node,ht,src,_⟩ := mm.typed _ _ _ mv.1
  have eq : t = f (oa.value 1) := (om.singleton 1).unique ht
    ((on_unary f (thresholdSymbol 1) _).mpr (oa.threshold_value 1))
  subst t
  have edge := on_formula f (MapClause.edge_qf n a (oa.value 1))
  rw [MapClause.realize_edge,MapClause.realize_edge] at edge
  have active : MapClause.Active n z a (oa.value 1) :=
    ⟨(on_unary f (SortTag.nodes n).symbol z).mp node,oa.threshold_value 1,edge.mp src.1⟩
  obtain ⟨c,tr⟩ := ma.total _ _ _ active
  have atom := on_formula f (MapClause.atom_qf n z a c)
  rw [MapClause.realize_atom,MapClause.realize_atom] at atom
  obtain ⟨σ,rfl⟩ := mm.unique _ _ _ _ (atom.mpr tr) mv.1
  refine ⟨c ∘ σ,⟨ma.perm _ _ _ tr (Equiv.refl _) σ,?_⟩,rfl⟩
  exact fun bad => mv.2 (funext fun j => congrArg f (congrFun bad j))

end Reflection

variable [DecidableEq A]

/-- Extend the birth assignment by a single latest point. The path remains
in the embedded carrier. A move using the new point as an input has only
old outputs, since the two vertex sorts are disjoint. -/
theorem Descends.one_point {p : ℕ → A} {U : Set A} {d : A → Ordinal.{0}}
    (D : Descends p U d) (f : A ↪[lang] M) {y : M} {d' : M → Ordinal.{0}}
    (ran : Set.range f = {x | x ≠ y})
    (agree : ∀ x, d' (f x) = d x) (later : ∀ x, d' (f x) < d' y)
    (oa : OrderLaws A) (om : OrderLaws M)
    (ma : ∀ n [NeZero n], MapLaws n A) (mm : ∀ n [NeZero n], MapLaws n M) :
    Descends (f ∘ p) (f '' U) d' := by
  rintro i _ _ ⟨a,b,mv,rfl,rfl⟩ out u hu
  by_cases fresh : y ∈ univ.image a
  · obtain ⟨_,_,_,src,_⟩ := (mm _).typed _ _ _ mv.1
    have dst := (((mm _).defined_iff om).mp mv).2
    have old : u ∈ Set.range f := by
      rw [ran]
      obtain ⟨j,_,rfl⟩ := mem_image.mp fresh
      obtain ⟨k,_,rfl⟩ := mem_image.mp hu
      intro eq
      exact om.disjoint (.vertices i) (.vertices (i+1)) (by simp) (a j)
        (src.2.1 j) (eq ▸ dst.2.1 k)
    obtain ⟨v,rfl⟩ := old
    exact ⟨y,fresh,later v⟩
  have old (j) : a j ∈ Set.range f := by
    rw [ran]
    exact fun eq => fresh (mem_image.mpr ⟨j,mem_univ _,eq⟩)
  choose a' ha using old
  obtain rfl : a = f ∘ a' := (funext ha).symm
  obtain ⟨b',back,rfl⟩ := pull_defined f oa om (ma _) (mm _) (z := p (i+1)) mv
  have outside : ¬ (↑(univ.image a') : Set A) ⊆ U := by
    intro inside
    apply out
    rintro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact ⟨a' j,inside (mem_image_of_mem _ (mem_univ j)),rfl⟩
  obtain ⟨k,_,rfl⟩ := mem_image.mp hu
  obtain ⟨x,hx,lt⟩ := D i _ _ ⟨a',b',back,rfl,rfl⟩ outside (b' k)
    (mem_image_of_mem _ (mem_univ k))
  refine ⟨f x,?_,?_⟩
  · rw [← image_image]
    exact mem_image_of_mem _ hx
  · rw [Function.comp_apply,agree,agree]
    exact lt

end
end VCSimpler.FO.FacePool.Levels
