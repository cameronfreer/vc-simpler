module

public import VCSimpler.FO.AuxiliaryLevelOneOrbitTrack

/-! # Pairing two histories level by level -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LevelOneOrbit

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Finset
open scoped Classical
open Survival

variable {M : Type} [lang.Structure M] [DecidableEq M] {A : Laws M}
  {p : ℕ → M} {U V : ℕ → Finset M} {i : ℕ} {x y : M}

/-- Order points and the actual path are fixed. The vertex bijections at
different levels are independent since S4 records images of entire edges. -/
def Pair (p : ℕ → M) (f : ∀ i, ↥(U i) ≃ ↥(V i)) (x y : M) :=
  (x = y ∧ (InOrder x ∨ ∃ i, x = p i)) ∨
    ∃ i, ∃ z : U i, z.val = x ∧ (f i z).val = y

namespace Pair

variable {f : ∀ i, ↥(U i) ≃ ↥(V i)} {z w : M}

omit [DecidableEq M] in
theorem flip (h : Pair p f x y) : Pair p (fun i => (f i).symm) y x := by
  rcases h with ⟨rfl,r⟩ | ⟨i,a,rfl,rfl⟩
  · exact .inl ⟨rfl,r⟩
  · exact .inr ⟨i,f i a,rfl,congrArg Subtype.val ((f i).symm_apply_apply a)⟩

variable (a : Track A p U) (b : Track A p V)

include a

theorem order (h : Pair p f x y) (hx : InOrder x) : y = x := by
  rcases h with ⟨rfl,_⟩ | ⟨i,u,rfl,_⟩
  · rfl
  · exact (A.order.disjoint .order (.vertices i) (by simp) _ hx (a.vertex u.property)).elim

theorem node (h : Pair p f x y) (hx : Node i x) : x = p i ∧ y = p i := by
  rcases h with ⟨rfl,hx'|⟨j,rfl⟩⟩ | ⟨j,u,rfl,_⟩
  · exact (A.order.disjoint .order (.nodes i) (by simp) _ hx' hx).elim
  · have eq : i = j := by
      by_contra ne
      exact A.order.disjoint (.nodes i) (.nodes j) (by simpa using ne) _ hx
        (A.marks.typed _ _ (a.path.marked j))
    subst j
    exact ⟨rfl,rfl⟩
  · exact (A.order.disjoint (.nodes i) (.vertices j) (by simp) _ hx (a.vertex u.property)).elim

theorem vertex (h : Pair p f x y) (hx : Vertex i x) :
    ∃ u : U i, u.val = x ∧ (f i u).val = y := by
  rcases h with ⟨rfl,ho|⟨j,rfl⟩⟩ | ⟨j,u,rfl,rfl⟩
  · exact (A.order.disjoint .order (.vertices i) (by simp) _ ho hx).elim
  · exact (A.order.disjoint (.nodes j) (.vertices i) (by simp) _
      (A.marks.typed _ _ (a.path.marked j)) hx).elim
  have eq : i = j := by
    by_contra ne
    exact A.order.disjoint (.vertices i) (.vertices j) (by simpa using ne) _ hx (a.vertex u.property)
  subst j
  exact ⟨u,rfl,rfl⟩

theorem unique (h : Pair p f x y) (g : Pair p f x z) : y = z := by
  rcases h with ⟨rfl,ho|⟨j,rfl⟩⟩ | ⟨j,u,rfl,rfl⟩
  · exact (g.order a ho).symm
  · exact (g.node a (A.marks.typed _ _ (a.path.marked j))).2.symm
  obtain ⟨v,hv,rfl⟩ := g.vertex a (a.vertex u.property)
  rw [Subtype.ext hv]

include b

theorem inj (h : Pair p f x y) (g : Pair p f z w) : x = z ↔ y = w :=
  ⟨fun e => h.unique a (e.symm ▸ g),fun e => h.flip.unique b (e.symm ▸ g.flip)⟩

omit b in
theorem members (h : Pair p f x y) (hx : Vertex i x) : x ∈ U i ∧ y ∈ V i := by
  obtain ⟨u,rfl,rfl⟩ := h.vertex a hx
  exact ⟨u.property,(f _ u).property⟩

theorem full {r s : Fin (width (i+1)) → M} (h : ∀ j, Pair p f (r j) (s j))
    (vr : ∀ j, Vertex i (r j)) (ir : Function.Injective r) :
    univ.image r = U i ∧ univ.image s = V i :=
  ⟨a.full ir (fun j => ((h j).members a (vr j)).1),
    b.full (fun j k eq => ir (((h j).inj a b (h k)).mpr eq))
      (fun j => ((h j).members a (vr j)).2)⟩

theorem weight (h : Pair p f x y) (g : Pair p f z w) {u v : M}
    (k : Pair p f u v) (e : Weight i x z u) : Weight i y w v := by
  obtain ⟨vx,vz,ne,o⟩ := A.weights.typed _ _ _ _ e
  obtain ⟨mx,my⟩ := h.members a vx
  obtain ⟨mz,mw⟩ := g.members a vz
  rw [k.order a o,A.weights.unique _ _ _ _ _ e (a.light mx mz ne)]
  exact b.light my mw (mt (h.inj a b g).mpr ne)

theorem row {r s : Fin (i+1) → Fin (width (i+1)) → M}
    (h : ∀ j k, Pair p f (r j k) (s j k)) (u : Pair p f x y) (v : Pair p f z w)
    (e : Row (i+1) r x z) : Row (i+1) s y w := by
  have t := A.typing _ _ _ _ e
  have size := fun j => full a b (h j) (t.vertex j) (t.edges A.order A.tables e j).1
  obtain ⟨rfl,rfl⟩ := (a.read (fun j => (size j).1) _ _).mp e
  exact (b.read (fun j => (size j).2) _ _).mpr
    ⟨u.order a (A.order.value_mem _),v.order a (A.order.value_mem _)⟩

theorem maps {r s : Fin (width (i+1)) → M} {t u : Fin (width (i+2)) → M}
    (z : Pair p f x y) (h : ∀ j, Pair p f (r j) (s j)) (k : ∀ j, Pair p f (t j) (u j))
    (tr : transfer (i+1) x r t) : transfer (i+1) y s u := by
  obtain ⟨_,nd,_,src,_⟩ := (A.maps _).typed _ _ _ tr
  obtain ⟨rfl,rfl⟩ := z.node a nd
  obtain ⟨er,es⟩ := full a b h src.2.1 src.2.2
  by_cases stop : t = fun _ => p (i+1)
  · subst t
    have eq : u = fun _ => p (i+1) := funext fun j => ((k j).node a nd).2
    rw [eq]
    apply b.undefined es
    by_contra ne
    obtain ⟨w,hw⟩ := ne_empty_iff_nonempty.mp ne
    have mv := a.move (i := i) ⟨_,((f (i+1)).symm ⟨w,hw⟩).property⟩
    obtain ⟨_,l,_,_,hl⟩ := id mv
    have test := mv.listed A r l er hl
    obtain ⟨σ,e⟩ := (A.maps _).unique _ _ _ _ tr test.1
    exact test.2 (by rw [e]; rfl)
  have out := target A (show DefinedTransfer _ _ _ _ from ⟨tr,stop⟩)
  obtain ⟨_,eu⟩ := full a b k out.2.1 out.2.2
  have live : (V (i+1)).Nonempty := by
    rw [← eu]
    exact ⟨_,mem_image_of_mem _ (mem_univ (Preimages.start (i+2)))⟩
  exact ((b.move live).listed A s u es eu).1

end Pair


end VCSimpler.FO.Auxiliary.LevelOneOrbit
