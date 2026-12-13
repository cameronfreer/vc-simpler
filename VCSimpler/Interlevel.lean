module

public import VCSimpler.NamedCharts
public import VCSimpler.OnePoint
public import VCSimpler.ProjectReceiver
public import TauCeti.ModelTheory.BackAndForth.Equivalence

/-! # Extending a finite chart match after projection by one stage -/

@[expose] public section

namespace VCSimpler.Reading

open Coding TauCeti

variable {M N : Type*} [chartLanguage.Structure M] [chartLanguage.Structure N]

/-- Reindex a common cover to start with the named root, allowing repetitions
and overlaps anywhere in the requested tuple. -/
theorem cover_tuple {ξ : Ordinal.{0}} {l : M → Stamp} (h : Lawful ξ l)
    {n q} (xs : Fin n → M) (inj : Function.Injective xs) (x : Fin q → M) :
    ∃ k, ∃ C : BaseChart (n+k), ∃ ys : Fin k → M, ExactDiagram C (Fin.append xs ys) ∧
      ∃ j : Fin q → Fin (n+k), ∀ i, Fin.append xs ys (j i) = x i := by
  obtain ⟨m,D,us,f,diag,eq⟩ := common_cover h (Sum.elim xs x)
  have root : us ∘ (f ∘ Sum.inl) = xs := funext fun i => congrFun eq (.inl i)
  have hf : Function.Injective (f ∘ Sum.inl) := Function.Injective.of_comp (f := us) (root.symm ▸ inj)
  obtain ⟨k,e,he⟩ := Chart.enumerate_node ⟨_,hf⟩
  let F := h.namedChart D us (names_self diag)
  let ys := us ∘ e ∘ Fin.natAdd n
  have front : Fin.append xs ys = us ∘ e := by
    funext i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left,Function.comp_apply,he]; exact (congrFun root i).symm
    | right i => rw [Fin.append_right]; rfl
  refine ⟨k,(F.reindex e).base,ys,?_,e.symm ∘ f ∘ Sum.inr,?_⟩
  · rw [front]
    exact diagram_of_names h ((diag.2 ..).mpr (F.reindex_embeds e).fits)
  · intro i
    rw [front]; simp only [Function.comp_apply,e.apply_symm_apply]
    exact congrFun eq (.inr i)

/-- The same indexed finite chart contains both tuples, including all labels.
The coordinate map may repeat indices. -/
def Match {n} (l : M → Stamp) (k : N → Stamp) (a : Fin n → M) (b : Fin n → N) : Prop :=
  ∃ m, ∃ C : BaseChart m, ∃ xs : Fin m → M, ∃ ys : Fin m → N, ∃ f : Fin n → Fin m,
    Names C xs ∧ Names C ys ∧ (∀ i, l (xs i) = k (ys i)) ∧ xs ∘ f = a ∧ ys ∘ f = b

namespace Match

variable {l : M → Stamp} {k : N → Stamp} {n} {a : Fin n → M} {b : Fin n → N}

theorem symm (h : Match l k a b) : Match k l b a := by
  obtain ⟨m,C,xs,ys,f,hx,hy,hs,ha,hb⟩ := h
  exact ⟨m,C,ys,xs,f,hy,hx,fun i => (hs i).symm,hb,ha⟩

theorem project (h : Match l k a b) (η : Ordinal.{0}) :
    Match (fun x => (l x).project η) (fun y => (k y).project η) a b := by
  obtain ⟨m,C,xs,ys,f,hx,hy,hs,ha,hb⟩ := h
  exact ⟨m,C,xs,ys,f,hx,hy,fun i => congrArg (Stamp.project η) (hs i),ha,hb⟩

theorem atomic {ξ : Ordinal.{0}} (u : Lawful ξ l) (v : Lawful ξ k) (h : Match l k a b) :
    SameAtomicType (L := chartLanguage) a b := by
  obtain ⟨m,C,xs,ys,f,hx,hy,_,rfl,rfl⟩ := h
  exact atomic_of_diagrams (diagram_of_names u hx) (diagram_of_names v hy) f

/-- A whole finite tuple costs just one stage of the hierarchy. -/
theorem extend_tuple {η : Ordinal.{0}} {q : ℕ}
    (u : Receiver (Order.succ η) l) (v : Receiver (Order.succ η) k) (h : Match l k a b) (x : Fin q → M) :
    ∃ y : Fin q → N, Match (fun z => (l z).project η) (fun z => (k z).project η)
      (Fin.append a x) (Fin.append b y) := by
  obtain ⟨m,C,xs,ys,f,hx,hy,hs,rfl,rfl⟩ := h
  obtain ⟨d,D,zs,diag,j,hj⟩ := cover_tuple u.1 xs (diagram_of_names u.1 hx).1 x
  let src := Fin.append xs zs
  let F := (u.1.namedChart D src (names_self diag)).project η (Order.le_succ η)
  have fits : C.Fits F.base (Fin.castAdd d) :=
    fits_of_names diag C _ (by simpa [Function.comp_def] using hx)
  have root (i) : (l (xs i)).project η = F.label (Fin.castAdd d i) := by
    simp [F,src,Lawful.namedChart,Chart.project]
  have test := (occurs_iff_cap u (D := F) fits hx root).mp ⟨zs,names_self diag,fun _ => rfl⟩
  rw [show l ∘ xs = k ∘ ys from funext hs] at test
  obtain ⟨ws,hn,hlabel⟩ := (occurs_iff_cap v (D := F) fits hy
    (fun i => (congrArg (Stamp.project η) (hs i)).symm.trans (root i))).mpr test
  let dst := Fin.append ys ws
  let g : Fin (n+q) → Fin (m+d) := Fin.append (Fin.castAdd d ∘ f) j
  refine ⟨dst ∘ j,m+d,D,src,dst,g,names_self diag,hn,fun i => (hlabel i).symm,?_,?_⟩
  · funext i; induction i using Fin.addCases <;> simp [src,g,Function.comp_def,hj]
  · funext i; induction i using Fin.addCases <;> simp [dst,g,Function.comp_def]

theorem extend {η : Ordinal.{0}}
    (u : Receiver (Order.succ η) l) (v : Receiver (Order.succ η) k) (h : Match l k a b) (x : M) :
    ∃ y : N, Match (fun z => (l z).project η) (fun z => (k z).project η)
      (Fin.snoc a x) (Fin.snoc b y) := by
  obtain ⟨y,hy⟩ := h.extend_tuple u v (fun _ : Fin 1 => x)
  exact ⟨y 0, by simpa only [Fin.append_right_eq_snoc] using hy⟩

end Match

theorem Match.depth (α : Ordinal.{0}) {l : M → Stamp} {k : N → Stamp}
    {n} {a : Fin n → M} {b : Fin n → N}
    (u : Receiver α l) (v : Receiver α k) (h : Match l k a b) :
    BFEquiv (L := chartLanguage) α n a b := by
  induction α using Ordinal.limitRecOn generalizing n l k with
  | zero => exact BFEquiv.zero.mpr (h.atomic u.1 v.1)
  | add_one α ih =>
    have u' := receiver_project u (Order.le_succ α)
    have v' := receiver_project v (Order.le_succ α)
    apply (BFEquiv.add_one α a b).mpr
    refine ⟨ih u' v' (h.project _),?_,?_⟩
    · intro x
      obtain ⟨y,hm⟩ := h.extend u v x
      exact ⟨y,ih u' v' hm⟩
    · intro y
      obtain ⟨x,hm⟩ := h.symm.extend v u y
      exact ⟨x,ih u' v' hm.symm⟩
  | limit α hl ih =>
    apply (BFEquiv.limit hl a b).mpr
    intro β hb
    have le := hb.le
    exact ih β hb (receiver_project u le) (receiver_project v le) (h.project _)

end VCSimpler.Reading
