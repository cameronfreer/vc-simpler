module

public import VCSimpler.FO.AuxiliaryBlank

/-! # Prescribing weights on a new level-one edge

In the unmarked diagram of height one no selector acts. Changing
nonlight weights to other nonlight weights leaves all table tests
unchanged. We do this on a fresh singleton before applying S5.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Rado

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset
open scoped Classical

variable {M : Type} [lang.Structure M]

/-- The level-one edge predicate. -/
def E (x : M) := ∃ t, Threshold 1 t ∧ Row 1 (fun _ _ => x) t t

theorem edge_iff (L : Laws M) (x : M) :
    E x ↔ Row 1 (fun _ _ => x) (L.order.value 1) (L.order.value 1) := by
  refine ⟨?_,fun h => ⟨_,L.order.threshold_value _,h⟩⟩
  rintro ⟨t,ht,h⟩
  rwa [← (L.order.threshold_iff _ _).mp ht]

theorem vertex (L : Laws M) {x : M} (h : E x) : Vertex 0 x := by
  obtain ⟨t,_,ht⟩ := h
  exact (L.typing 1 _ t t ht).vertex 0 ⟨0,by decide⟩

/-- A light pair would give two edges in a level-one table. -/
theorem weight_gt (L : Laws M) {x y u : M} (hx : E x) (hy : E y)
    (w : Weight 0 x y u) : Below (L.order.value 1) u := by
  rcases L.weights.gap_value L.order w with rfl | high
  · have ne := (L.weights.typed _ _ _ _ w).2.2.1
    let U : Finset M := {x,y}
    have vert : ∀ a ∈ U, Vertex 0 a := by
      simp only [U,mem_insert,mem_singleton]
      rintro _ (rfl|rfl)
      · exact vertex L hx
      · exact vertex L hy
    have light : LightSet 0 (U : Set M) := by
      apply (L.weights.light_iff_pairs L.order vert).mpr
      simp only [U,mem_coe,mem_insert,mem_singleton]
      rintro _ (rfl|rfl) _ (rfl|rfl) neq
      · exact (neq rfl).elim
      · exact w
      · exact L.weights.symm _ _ _ _ w
      · exact (neq rfl).elim
    have mem (a) (ha : E a) (m : a ∈ U) : {a} ∈ edgesOn L.toLocalLaws 1 U := by
      refine (mem_edgesOn _).mpr ⟨singleton_subset_iff.mpr m,fun _ => a,(edge_iff L a).mp ha,?_⟩
      change (univ : Finset (Fin 1)).image (fun _ => a) = _
      simp
    have eq := Finset.card_le_one.mp (edgesOn_bound L.toLocalLaws (n := 1) U vert light)
      _ (mem x hx (by simp [U])) _ (mem y hy (by simp [U]))
    exact (ne (Finset.singleton_inj.mp eq)).elim
  · exact high

namespace Prescribe

variable (z : M) (S : Set M) (f : M → M)

def change (x y u : M) : Prop :=
  if x = z ∧ y ∈ S then u = f y
  else if y = z ∧ x ∈ S then u = f x else Weight 0 x y u

def edit : (n : ℕ) → (Fin n → M) → UnsignedCode.Symbol → Prop → Prop
  | 3, v, ⟨1,.weight⟩, _ => change z S f (v 0) (v 1) (v 2)
  | _, _, _, old => old

@[instance_reducible] def model : lang.Structure M where
  RelMap {n} r v := edit z S f n v r.val (RelMap r v)

theorem unchanged {k : ℕ} (r : lang.Relations k) (a : Fin k → M)
    (off : ∀ i, a i ≠ z) : (model z S f).RelMap r a ↔ RelMap r a := by
  rcases r with ⟨⟨j,t⟩,rfl⟩
  match j,t with
  | 0,.order | 0,.initial | 0,.lt | 1,.nodes | 1,.vertices | 1,.constant | 1,.marked
  | 1,.similarity | 1,.table => rfl
  | 1,.weight =>
    change Fin 3 → M at a
    change ∀ i : Fin 3, a i ≠ z at off
    change change z S f (a 0) (a 1) (a 2) ↔ RelMap (weightSymbol 0) a
    rw [change,ite_eq_right (fun h : a 0 = z ∧ a 1 ∈ S => off 0 h.1),
      ite_eq_right (fun h : a 1 = z ∧ a 0 ∈ S => off 1 h.1)]
    unfold Weight
    rw [show ![a 0,a 1,a 2] = a by funext j; fin_cases j <;> rfl]
  | j+2,t =>
    have aux (k : ℕ) (b : Fin k → M) (old : Prop) :
        edit z S f k b ⟨j+2,t⟩ old = old := by
      match k with
      | 0 | 1 | 2 | 3 | _+4 => rfl
    exact iff_of_eq (aux _ _ _)

theorem row (n : ℕ) [NeZero n] (a : Family n (width n) M) (u v : M) :
    @Row M (model z S f) n _ a u v ↔ Row n a u v := by
  have aux (k : ℕ) (b : Fin k → M) (old : Prop) :
      edit z S f k b (UnsignedCode.ForRule.tableSymbol .factorial n).val old = old := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => cases n <;> match k with
      | 0 | 1 | 2 | 3 | _+4 => rfl
  exact iff_of_eq (aux _ _ _)

private theorem sim (i : ℕ) (x y u : M) :
    @Similarity M (model z S f) i x y u ↔ Similarity i x y u := by cases i <;> rfl

variable {z S f} {L : Laws M}

/-- All pairs being changed were already heavy. -/
structure Request (L : Laws M) (z : M) (S : Set M) (f : M → M) : Prop where
  old : ∀ x ∈ S, Weight 0 z x (L.order.value 2)
  high : ∀ x ∈ S, Below (L.order.value 1) (f x)

variable (h : Request L z S f)

include h

private theorem weightCases (i : ℕ) (x y : M) :
    (∀ u, @Weight M (model z S f) i x y u ↔ Weight i x y u) ∨
    (i = 0 ∧ Weight 0 x y (L.order.value 2) ∧
      ∃ t, Below (L.order.value 1) t ∧ ∀ u, @Weight M (model z S f) i x y u ↔ u = t) := by
  cases i with
  | succ i => exact .inl fun _ => Iff.rfl
  | zero =>
    change (∀ u, change z S f x y u ↔ _) ∨ (_ ∧ _ ∧ ∃ t, _ ∧ ∀ u, change z S f x y u ↔ _)
    unfold change
    by_cases a : x = z ∧ y ∈ S
    · simp only [ite_eq_left a]
      exact .inr ⟨trivial,a.1.symm ▸ h.old _ a.2,_,h.high _ a.2,fun _ => Iff.rfl⟩
    simp only [ite_eq_right a]
    by_cases b : y = z ∧ x ∈ S
    · simp only [ite_eq_left b]
      exact .inr ⟨trivial,b.1.symm ▸ L.weights.symm _ _ _ _ (h.old _ b.2),_,
        h.high _ b.2,fun _ => Iff.rfl⟩
    exact .inl fun _ => iff_of_eq (ite_eq_right b)

private theorem weights : @WeightLaws M (model z S f) := by
  have w := L.weights
  refine @WeightLaws.mk M (model z S f) ?_ ?_ ?_ ?_ ?_
  · intro i x y vx vy ne
    rcases weightCases h i x y with old | ⟨_,_,t,_,eq⟩
    · obtain ⟨t,ht⟩ := w.total i x y vx vy ne
      exact ⟨t,(old _).mpr ht⟩
    exact ⟨t,(eq _).mpr rfl⟩
  · intro i x y u wu
    rcases weightCases h i x y with old | ⟨rfl,v,t,high,eq⟩
    · exact w.typed _ _ _ _ ((old _).mp wu)
    obtain ⟨a,b,ne,_⟩ := w.typed _ _ _ _ v
    obtain rfl := (eq _).mp wu
    exact ⟨a,b,ne,(L.order.typed _ _ high).2⟩
  · intro i x y u
    cases i with
    | succ i => exact w.symm (i+1) x y u
    | zero =>
      change change z S f x y u → change z S f y x u
      unfold change
      split_ifs with a b c <;> first | exact id | exact w.symm 0 x y u | grind
  · intro i x y u v a b
    rcases weightCases h i x y with old | ⟨_,_,_,_,eq⟩
    · exact w.unique _ _ _ _ _ ((old _).mp a) ((old _).mp b)
    exact ((eq _).mp a).trans ((eq _).mp b).symm
  · intro i x y u wu
    rcases weightCases h i x y with old | ⟨rfl,_,_,high,eq⟩
    · exact w.gap _ _ _ _ ((old _).mp wu)
    obtain rfl := (eq _).mp wu
    exact .inr ⟨_,L.order.threshold_value _,high⟩

private theorem light (i : ℕ) (x y t : M) (ht : Threshold 0 t) :
    @Weight M (model z S f) i x y t ↔ Weight i x y t := by
  rw [(L.order.threshold_iff _ _).mp ht]
  rcases weightCases h i x y with old | ⟨rfl,w,u,hu,eq⟩
  · exact old _
  rw [eq]
  refine iff_of_false ?_ (fun v => (by decide : (0 : ℕ) ≠ 2)
    (L.order.value_injective (L.weights.unique _ _ _ _ _ v w)))
  intro e
  rw [← e] at hu
  exact (Nat.not_lt_zero 1) ((L.order.value_lt_iff _ _).mp hu)

theorem laws : @FiniteLaws 1 M (model z S f) MapBlockLaws := by
  have o := (L.finiteLaws_through 1).order
  have d := L.nodes
  refine @FiniteLaws.mk 1 M (model z S f) MapBlockLaws
    (@FiniteOrderLaws.mk _ M (model z S f) o.disjoint o.typed o.irrefl o.trans o.linear
      o.threshold_mem o.singleton o.increasing)
    (@NodeLaws.mk M (model z S f) d.parent_typed d.parent ?_ ?_ ?_ ?_ ?_ ?_)
    (weights h) ?_ ?_ ?_ ?_ ?_
  · simp only [sim]; exact d.similarity_typed
  · simp only [sim]; exact d.similarity
  · simp only [sim]; exact d.symm
  · simp only [sim]; exact d.floor
  · simp only [sim]; exact d.ultrametric
  · simp only [sim]; exact d.monotone
  · intro n nz a u v r
    have t := L.typing _ _ _ _ ((row z S f n a u v).mp r)
    refine @RowTyped.mk M (model z S f) n nz a u v t.vertex ?_ t.grade t.entry
    exact fun u hu i j k m ne => (light h _ _ _ _ hu).mpr (t.light _ hu i j k m ne)
  · intro n k nz le x t tt li
    have eq : @readTable n k _ M (model z S f) x t = readTable x t :=
      funext fun a => funext fun u => funext fun v => propext (row z S f _ _ _ _)
    rw [eq]
    exact L.tables n k le x t tt ⟨li.1,fun i j ne => (light h _ _ _ _ (tt 0)).mp (li.2 i j ne)⟩
  all_goals intro n nz lt; have := NeZero.pos n; omega

omit h in
theorem root {P : Set M} (c : ClosedThrough 1 P) (fresh : z ∉ P) :
    @ClosedThrough M (model z S f) 1 P := by
  refine @ClosedThrough.mk M (model z S f) 1 P ?_ ?_ c.threshold ?_ ?_
  · intro i lt; omega
  · intro i nz lt; have := NeZero.pos i; omega
  · intro i hi x hx y hy t a
    exact c.similarity i hi x hx y hy t ((sim z S f i _ _ _).mp a)
  · intro i hi x hx y hy t a
    obtain rfl : i = 0 := by omega
    change change z S f x y t at a
    have nx : x ≠ z := fun e => fresh (e ▸ hx)
    have ny : y ≠ z := fun e => fresh (e ▸ hy)
    simp only [change,nx,ny,false_and,ite_false] at a
    exact c.weight _ hi x hx y hy t a

theorem enlarged {P : Set M} (c : ClosedThrough 1 P) (fresh : z ∉ P)
    (vz : Vertex 0 z) (cross : ∀ x ∈ P, Vertex 0 x → Weight 0 z x (L.order.value 2))
    (two : L.order.value 2 ∈ P) (values : ∀ x ∈ S, f x ∈ P) :
    @ClosedThrough M (model z S f) 1 (insert z P) := by
  have cp := root (S := S) (f := f) c fresh
  have vert (x : M) (hx : x ∈ insert z P) (n : Node 0 x) : x ∈ P :=
    hx.resolve_left fun eq => L.order.disjoint (.vertices 0) (.nodes 0) (by decide) z vz (eq ▸ n)
  have one (x : M) (hx : x ∈ P) (t : M) (m : @Weight M (model z S f) 0 z x t) : t ∈ P := by
    change change z S f z x t at m
    have nx : x ≠ z := fun e => fresh (e ▸ hx)
    by_cases a : x ∈ S
    · have e : t = f x := by simpa [change,a] using m
      exact e.symm ▸ values _ a
    have w : Weight 0 z x t := by simpa [change,a,nx] using m
    rw [L.weights.unique _ _ _ _ _ w (cross x hx (L.weights.typed _ _ _ _ w).2.1)]
    exact two
  refine @ClosedThrough.mk M (model z S f) 1 _ ?_ ?_
    (fun i le x t => .inr (c.threshold i le x t)) ?_ ?_
  · intro i lt; omega
  · intro i nz lt; have := NeZero.pos i; omega
  · intro i hi x hx y hy t a
    obtain rfl : i = 0 := by omega
    obtain ⟨nx,ny,_⟩ := L.nodes.similarity_typed 0 x y t ((sim z S f 0 _ _ _).mp a)
    let := model z S f
    exact .inr (cp.similarity _ hi _ (vert _ hx nx) _ (vert _ hy ny) t a)
  · intro i hi x hx y hy t a
    obtain rfl : i = 0 := by omega
    have wt := weights (show Request L z S f from h)
    let := model z S f
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · exact ((wt.typed _ _ _ _ a).2.2.1 rfl).elim
    · exact .inr (one y hy t a)
    · exact .inr (one x hx t (wt.symm _ _ _ _ a))
    · exact .inr (cp.weight _ hi _ hx _ hy t a)

end Prescribe
end VCSimpler.FO.Auxiliary.Rado
