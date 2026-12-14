module

public import VCSimpler.FO.AuxiliaryLevelOneOrbitAtoms

/-! # Finite cuts carrying an entire singleton history -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LevelOneOrbit

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset
open scoped Classical
open Survival
open Restriction
variable {M : Type} [lang.Structure M] [DecidableEq M] {A : Laws M}
  {p : ℕ → M} {U V : ℕ → Finset M} {i : ℕ} {x y : M}

noncomputable def domain (A : Laws M) (p : ℕ → M) (U : ℕ → Finset M) (k : ℕ) : Set M :=
  Set.range (fun j : Fin (k+2) => A.order.value j.val) ∪
  (Set.range (fun j : Fin (k+1) => p j.val) ∪ ⋃ j : Fin (k+1), (U j.val : Set M))

namespace Track

variable (a : Track A p U) {k : ℕ}

omit [DecidableEq M] in
theorem mem_dom (h : x ∈ U i) (le : i ≤ k) : x ∈ domain A p U k :=
  .inr (.inr (Set.mem_iUnion.mpr ⟨⟨i,Nat.lt_succ_of_le le⟩,h⟩))

omit [DecidableEq M] in
theorem select (f : ∀ i, ↥(U i) ≃ ↥(V i)) (x : domain A p U k) :
    ∃ y, Pair p f x.val y := by
  rcases x with ⟨x,⟨j,rfl⟩|⟨j,rfl⟩|h⟩
  · exact ⟨_,.inl ⟨rfl,.inl (A.order.value_mem _)⟩⟩
  · exact ⟨_,.inl ⟨rfl,.inr ⟨j.val,rfl⟩⟩⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
  exact ⟨_,.inr ⟨j.val,⟨x,hj⟩,rfl,rfl⟩⟩

include a

theorem cut (k : ℕ) {F : Finset (Run p)} (endEq : supportAt F k = U k) :
    FullCut p F k (domain A p U k) := by
  let D := domain A p U k
  have path (j) (hj : j ≤ k) : p j ∈ D := .inr (.inl ⟨⟨j,Nat.lt_succ_of_le hj⟩,rfl⟩)
  have node (x) (h : x ∈ D) (j) (v : Node j x) : x = p j := by
    obtain ⟨y,m⟩ := select (A := A) (p := p) (k := k) (U := U) (V := U) (fun _ => Equiv.refl _) ⟨x,h⟩
    exact (m.node a v).1
  have vert (x) (h : x ∈ D) (j) (v : Vertex j x) : x ∈ U j := by
    obtain ⟨y,m⟩ := select (A := A) (p := p) (k := k) (U := U) (V := U) (fun _ => Equiv.refl _) ⟨x,h⟩
    exact (m.members a v).1
  refine ⟨(Set.finite_range _).union ((Set.finite_range _).union
    (Set.finite_iUnion fun _ => Finset.finite_toSet _)),?_,?_,path,fun x h => node x h k,?_⟩
  · constructor
    · intro i lt x hx y par
      rw [node x hx _ (A.nodes.parent_typed _ _ _ par).1] at par
      have eq := (A.nodes.parent _ _ (A.marks.typed _ _ (a.path.marked (i+1)))).unique
        par (a.path.parent i)
      exact eq.symm ▸ path i (by omega)
    · intro n nz lt z hz t ht y tr
      cases n with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ i =>
        obtain ⟨_,nd,_,src,_⟩ := (A.maps _).typed _ _ _ tr
        have ez := node z hz _ nd
        by_cases e : y = fun _ => z
        · rw [e]
          rintro _ ⟨_,rfl⟩
          exact hz
        have d : DefinedTransfer (i+1) (p (i+1)) t y := by rw [← ez]; exact ⟨tr,e⟩
        have sub : Set.range t ⊆ (↑(U i) : Set M) := by
          rintro _ ⟨j,rfl⟩
          exact vert _ (ht (Set.mem_range_self j)) _ (src.2.1 j)
        exact fun x hx => mem_dom ((a.step i x).mpr ⟨t,y,d,sub,hx⟩) (by omega)
    · intro i le t h
      exact .inl ⟨⟨i,Nat.lt_succ_of_le le⟩,((A.order.threshold_iff i t).mp h).symm⟩
    · intro i _ x hx y hy t sim
      obtain ⟨vx,vy,ne,_⟩ := A.nodes.similarity_typed i x y t sim
      exact (ne ((node x hx _ vx).trans (node y hy _ vy).symm)).elim
    · intro i _ x hx y hy t wt
      obtain ⟨vx,vy,ne,_⟩ := A.weights.typed i x y t wt
      have w := a.light (vert x hx _ vx) (vert y hy _ vy) ne
      exact .inl ⟨0,(A.weights.unique _ _ _ _ _ wt w).symm⟩
  · rintro _ (⟨j,rfl⟩|⟨j,rfl⟩|h)
    · exact .inl (A.order.value_mem _)
    · exact .inr (.inl ⟨j.val,j.isLt,A.marks.typed _ _ (a.path.marked _)⟩)
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    exact .inr (.inr ⟨j.val,j.isLt,a.vertex hj⟩)
  · intro x vx
    rw [endEq]
    exact ⟨fun hx => vert x hx k vx,fun hx => mem_dom hx le_rfl⟩

end Track


end VCSimpler.FO.Auxiliary.LevelOneOrbit
