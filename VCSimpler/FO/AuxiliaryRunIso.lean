module

public import VCSimpler.FO.AuxiliarySystem
public import VCSimpler.FO.UnsignedHeight

/-! # Transporting paths, moving edges and runs

An isomorphism of the auxiliary structures sends marked paths to
marked paths and induces a bijection on classes of surviving runs.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival.Transport

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset UnsignedCode

variable {M N : Type} [lang.Structure M] [lang.Structure N]
  (e : M ≃[lang] N) {p : ℕ → M} {n : ℕ}

theorem unary (R : lang.Relations 1) (x : M) :
    RelMap R ![e x] ↔ RelMap R ![x] := by
  have eq : e ∘ ![x] = ![e x] := by funext i; fin_cases i; rfl
  rw [← eq,e.map_rel]

theorem binary (R : lang.Relations 2) (x y : M) :
    RelMap R ![e x,e y] ↔ RelMap R ![x,y] := by
  have eq : e ∘ ![x,y] = ![e x,e y] := by funext i; fin_cases i <;> rfl
  rw [← eq,e.map_rel]

theorem path (h : MarkedPath p) : MarkedPath (e ∘ p) where
  marked i := (unary e (markSymbol i) _).mpr (h.marked i)
  parent i := (binary e (parentSymbol i) _ _).mpr (h.parent i)

theorem value (l : OrderLaws M) (m : OrderLaws N) (i : ℕ) :
    e (l.value i) = m.value i :=
  (m.threshold_iff _ _).mp ((unary e (thresholdSymbol i) _).mpr (l.threshold_value i))

include e in
theorem cofinal {l : OrderLaws M} (m : OrderLaws N) (h : l.Cofinal) : m.Cofinal := by
  intro y hy
  obtain ⟨x,rfl⟩ := e.bijective.2 y
  obtain ⟨i,hi⟩ := h x ((unary e SortTag.order.symbol x).mp hy)
  refine ⟨i,?_⟩
  rw [← value e l m]
  exact fun ht => hi ((binary e ltSymbol _ _).mp ht)

variable [NeZero n]

theorem row (a : Fin n → Fin (width n) → M) (x y : M) :
    Row n (fun i => e ∘ a i) (e x) (e y) ↔ Row n a x y := by
  have eq : ForRule.pack .factorial (fun i => e ∘ a i) (e x) (e y) =
      e ∘ ForRule.pack .factorial a x y := by
    funext i
    cases i using Fin.addCases with
    | left i => simp [ForRule.pack, Function.uncurry]
    | right i => by_cases h : i = 0 <;> simp [ForRule.pack,h]
  unfold Row
  rw [eq,e.map_rel]

theorem defined {z : M} {a : Fin (width n) → M} {y : Fin (width (n+1)) → M}
    (h : DefinedTransfer n z a y) : DefinedTransfer n (e z) (e ∘ a) (e ∘ y) := by
  have eq : transferPack n (e z) (e ∘ a) (e ∘ y) = e ∘ transferPack n z a y := by
    funext i
    cases i using Fin.addCases with
    | left i => cases i using Fin.addCases <;> simp [transferPack]
    | right i => simp [transferPack]
  constructor
  · unfold transfer
    rw [eq,e.map_rel]
    exact h.1
  · exact fun hh => h.2 (funext fun i => e.bijective.1 (congrFun hh i))

variable [DecidableEq M] [DecidableEq N]

abbrev mapSet (U : Finset M) : Finset N := U.map e.toEquiv.toEmbedding

theorem list_map {k : ℕ} (a : Fin k → M) :
    univ.image (e ∘ a) = mapSet e (univ.image a) := by
  ext y
  simp only [mapSet,mem_map,mem_image,mem_univ,true_and,Function.comp_apply]
  exact ⟨fun ⟨i,h⟩ => ⟨_,⟨i,rfl⟩,h⟩,fun ⟨x,⟨i,h⟩,hx⟩ => ⟨i,h.symm ▸ hx⟩⟩

theorem moves {z : M} {A B : Finset M} (h : Moves n z A B) :
    Moves n (e z) (mapSet e A) (mapSet e B) := by
  obtain ⟨a,b,d,rfl,rfl⟩ := h
  exact ⟨_,_,defined e d,list_map e a,list_map e b⟩

def run (r : Run p) : Run (e ∘ p) where
  edge i := mapSet e (r.edge i)
  follows i h := moves e (r.follows i h)

theorem meet {r s : Run p} : (run e r).meet (run e s) ↔ r.meet s :=
  ⟨fun ⟨i,eq⟩ => ⟨i,map_injective e.toEquiv.toEmbedding eq⟩,
    fun ⟨i,eq⟩ => ⟨i,congrArg (mapSet e) eq⟩⟩

theorem run_surjective : Function.Surjective (run e (p := p)) := by
  intro s
  let a (i : ℕ) := mapSet e.symm (s.edge i)
  have h : Follows p a 0 := by
    intro i hi
    have m := moves e.symm (s.follows i hi)
    rw [Function.comp_apply,e.symm_apply_apply] at m
    exact m
  refine ⟨⟨a,h⟩,?_⟩
  have back : ∀ i, mapSet e (a i) = s.edge i :=
    fun i => e.toEquiv.finsetCongr.apply_symm_apply _
  cases s
  unfold run
  congr 1
  exact funext back

noncomputable def points (l : Laws M) (m : Laws N) : Point l p ≃ Point m (e ∘ p) :=
  Equiv.ofBijective (Quotient.map (run e) (fun _ _ h => (meet e).mpr h)) (by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with
      | _ r =>
        induction y using Quotient.inductionOn with
        | _ s =>
          intro h
          exact Quotient.sound ((meet e (r := r) (s := s)).mp (Quotient.exact h))
    · intro y
      induction y using Quotient.inductionOn with
      | _ s =>
        obtain ⟨r,rfl⟩ := run_surjective e s
        exact ⟨point l r,rfl⟩)

theorem points_apply (l : Laws M) (m : Laws N) (r : Run p) :
    points e l m (point l r) = point m (run e r) := rfl

end VCSimpler.FO.Auxiliary.Survival.Transport
