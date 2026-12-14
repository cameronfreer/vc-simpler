module

public import VCSimpler.FO.TriangleTheory

/-! # Erasing the matching in each owner fibre

Distinct paired tips retain exactly one common neighbor. Every nonedge
of the original graph involving a tip has infinitely many common neighbors
after erasure, and distinct owners have none.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Erasure

open FirstOrder FirstOrder.Language HubFormulas

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {x y z o : V}

def Shared (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ o, Owner G o ∧ G.Adj o x ∧ G.Adj o y

def erase (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ Shared G x y
  symm := ⟨fun _ _ a => ⟨a.1.symm,fun ⟨o,h,b,c⟩ => a.2 ⟨o,h,c,b⟩⟩⟩
  loopless := ⟨fun _ a => a.1.ne rfl⟩

def Pair (H : SimpleGraph V) (x y : V) : Prop :=
  x ≠ y ∧ ∃! z, H.Adj x z ∧ H.Adj y z

theorem Pair.swap (p : Pair G x y) : Pair G y x := by
  obtain ⟨ne,z,h,u⟩ := p
  exact ⟨ne.symm,z,h.symm,fun w hw => u w hw.symm⟩

def restore (H : SimpleGraph V) : SimpleGraph V where
  Adj x y := H.Adj x y ∨ Pair H x y
  symm := ⟨fun _ _ a => a.imp SimpleGraph.Adj.symm Pair.swap⟩
  loopless := ⟨fun _ a => a.elim (fun h => h.ne rfl) (fun h => h.1 rfl)⟩

def Center (H : SimpleGraph V) (x : V) : Prop :=
  ∃ y, x ≠ y ∧ ¬ H.Adj x y ∧ ¬ ∃ z, H.Adj x z ∧ H.Adj y z

def Rich (G : SimpleGraph V) : Prop := {o | Owner G o}.Infinite

section Recovery

variable (L : Laws G) (E : SparseExtension G) (I : Rich G)

include L

theorem owner_adj (ho : Owner G o) (a : G.Adj o x) : (erase G).Adj o x :=
  ⟨a,fun ⟨_,hp,b,_⟩ => owners_nonadjacent L hp ho b⟩

theorem foreign_adj (ho : Owner G o) (a : G.Adj o x) (b : ¬ G.Adj o y)
    (c : G.Adj x y) : (erase G).Adj x y := by
  refine ⟨c,?_⟩
  rintro ⟨p,hp,px,py⟩
  exact b (owner_unique L ho hp a px ▸ py)

theorem triangle_free (x y z : V) : ¬ Tri (erase G) x y z := by
  rintro ⟨xy,xz,yz⟩
  have t : Tri G x y z := ⟨xy.1,xz.1,yz.1⟩
  rcases (L.unique t).1 with h|h|h
  · exact yz.2 ⟨x,h,xy.1,xz.1⟩
  · exact xz.2 ⟨y,h,xy.1.symm,yz.1⟩
  · exact xy.2 ⟨z,h,xz.1.symm,yz.1.symm⟩

theorem paired (a : G.Adj x y) (h : Shared G x y) : Pair (erase G) x y := by
  obtain ⟨o,ho,ox,oy⟩ := h
  refine ⟨a.ne,o,⟨(owner_adj L ho ox).symm,(owner_adj L ho oy).symm⟩,?_⟩
  intro z hz
  have t : Tri G x o y := ⟨ox.symm,a,oy⟩
  exact (tip_triangle L (owner_neighbor L ho ox) t
    (show Tri G x z y from ⟨hz.1.1,a,hz.2.1.symm⟩)).resolve_right hz.2.ne'

include E

private theorem many (ho : Owner G o) {A : Set V} (fin : A.Finite)
    (tips : ∀ a ∈ A, Tip G a) (ind : Independent G A) (foreign : ∀ a ∈ A, ¬ G.Adj o a) :
    {z | (erase G).Adj o z ∧ ∀ a ∈ A, (erase G).Adj a z}.Infinite := by
  intro small
  obtain ⟨z,_,t,fresh,_,edges⟩ := E o ho _ A (fin.union small)
    (by
      rintro x (hx|hx)
      · exact tips x hx
      · exact owner_neighbor L ho hx.1.1) Set.subset_union_left ind foreign
  exact fresh (.inr ⟨owner_adj L ho t.1,fun a ha =>
    (foreign_adj L ho t.1 (foreign a ha) ((edges a (.inl ha)).1.mpr ha)).symm⟩)

theorem many_cross (ho : Owner G o) (hx : Tip G x) (a : ¬ G.Adj o x) :
    {z | (erase G).Adj o z ∧ (erase G).Adj x z}.Infinite := by
  apply (many L E ho (Set.finite_singleton x) (by simpa using hx)
    (by rintro u (rfl : u = x) v (rfl : v = u); exact G.irrefl)
    (by simpa using a)).mono
  exact fun _ h => ⟨h.1,h.2 x rfl⟩

include I

omit E in
private theorem fresh_owner {A : Set V} (fin : A.Finite) (tips : ∀ a ∈ A, Tip G a) :
    ∃ o, Owner G o ∧ ∀ a ∈ A, ¬ G.Adj o a := by
  classical
  let f : V → V := fun a => if h : Tip G a then (tip_owner L h).exists.choose else a
  obtain ⟨o,ho,fr⟩ := Set.Infinite.exists_notMem_finite I (fin.image f)
  refine ⟨o,ho,fun a ha e => fr ⟨a,ha,?_⟩⟩
  simp only [f,tips a ha,dite_true]
  exact (tip_owner L (tips a ha)).unique (tip_owner L (tips a ha)).exists.choose_spec ⟨ho,e⟩

theorem many_common (hx : Tip G x) (a : ¬ G.Adj x y) :
    {z | (erase G).Adj x z ∧ (erase G).Adj y z}.Infinite := by
  by_cases hy : Owner G y
  · apply (many_cross L E hy hx (fun e => a e.symm)).mono
    exact fun _ h => h.symm
  have fin : ({x,y} : Set V).Finite := (Set.finite_singleton y).insert x
  have tips : ∀ z ∈ ({x,y} : Set V), Tip G z := by
    simp [hx,(tip_iff L y).mpr hy]
  obtain ⟨o,ho,fr⟩ := fresh_owner L I fin tips
  have ind : Independent G {x,y} := by
    intro u hu v hv
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact G.irrefl
    · exact a
    · exact fun e => a e.symm
    · exact G.irrefl
  apply (many L E ho fin tips ind fr).mono
  exact fun _ h => ⟨h.2 x (by simp),h.2 y (by simp)⟩

theorem center_iff (x : V) : Center (erase G) x ↔ Owner G x := by
  constructor
  · rintro ⟨y,_,a,b⟩
    by_contra hx
    have t := (tip_iff L x).mpr hx
    by_cases e : G.Adj x y
    · have s : Shared G x y := by_contra fun h => a ⟨e,h⟩
      exact b (paired L e s).2.exists
    exact b (many_common L E I t e).nonempty
  · intro hx
    obtain ⟨y,hy,ne⟩ := Set.Infinite.exists_notMem_finite I (Set.finite_singleton x)
    refine ⟨y,Ne.symm ne,fun e => owners_nonadjacent L hx hy e.1,?_⟩
    rintro ⟨z,a,b⟩
    exact ne (owner_unique L hx hy a.1 b.1)

private theorem pair_adj_tip (p : Pair (erase G) x y) (hx : Tip G x) : G.Adj x y := by
  by_contra ne
  obtain ⟨_,z,_,uniq⟩ := p
  apply many_common L E I hx ne
  exact (Set.finite_singleton z).subset fun w h => uniq w h

theorem pair_iff (x y : V) : Pair (erase G) x y ↔ G.Adj x y ∧ Shared G x y := by
  refine ⟨fun p => ?_,fun h => paired L h.1 h.2⟩
  obtain ⟨z,a,b⟩ := p.2.exists
  have e : G.Adj x y := by
    by_cases hx : Owner G x
    · by_cases hy : Owner G y
      · exact (p.1 (owner_unique L hy hx b.1 a.1)).elim
      · exact (pair_adj_tip L E I p.swap ((tip_iff L y).mpr hy)).symm
    · exact pair_adj_tip L E I p ((tip_iff L x).mpr hx)
  exact ⟨e,by_contra fun ns => triangle_free L x y z ⟨⟨e,ns⟩,a,b⟩⟩

theorem restore_erase : restore (erase G) = G := by
  ext x y
  change ((G.Adj x y ∧ ¬ Shared G x y) ∨ Pair (erase G) x y) ↔ G.Adj x y
  rw [pair_iff L E I]
  tauto

end Recovery

theorem pair_iso (f : G ≃g H) (x y : V) : Pair H (f x) (f y) ↔ Pair G x y := by
  have aux {A B : Type} {J : SimpleGraph A} {K : SimpleGraph B} (e : J ≃g K)
      {u v : A} (p : Pair J u v) : Pair K (e u) (e v) := by
    obtain ⟨ne,w,⟨a,b⟩,uniq⟩ := p
    refine ⟨e.injective.ne ne,e w,⟨e.map_rel_iff.mpr a,e.map_rel_iff.mpr b⟩,?_⟩
    intro t ht
    obtain ⟨q,rfl⟩ := e.surjective t
    exact congrArg e (uniq _ ⟨e.map_rel_iff.mp ht.1,e.map_rel_iff.mp ht.2⟩)
  exact ⟨fun p => by simpa using aux f.symm p,aux f⟩

def restoreIso (f : G ≃g H) : restore G ≃g restore H where
  toEquiv := f.toEquiv
  map_rel_iff' := or_congr f.map_rel_iff (pair_iso f _ _)

private theorem erase_map (f : G ≃g H) (a : (erase G).Adj x y) : (erase H).Adj (f x) (f y) := by
  refine ⟨f.map_rel_iff.mpr a.1,?_⟩
  rintro ⟨z,hz,b,c⟩
  obtain ⟨o,rfl⟩ := f.surjective z
  exact a.2 ⟨o,by simpa using hz.map f.symm.toEmbedding,f.map_rel_iff.mp b,f.map_rel_iff.mp c⟩

def eraseIso (f : G ≃g H) : erase G ≃g erase H where
  toEquiv := f.toEquiv
  map_rel_iff' := by
    intro x y
    change (erase H).Adj (f x) (f y) ↔ _
    exact ⟨fun a => by simpa using erase_map f.symm a,erase_map f⟩

theorem iso_iff (L : Laws G) (E : SparseExtension G) (I : Rich G)
    (K : Laws H) (F : SparseExtension H) (J : Rich H) :
    Nonempty (erase G ≃g erase H) ↔ Nonempty (G ≃g H) := by
  refine ⟨fun ⟨f⟩ => ?_, fun ⟨f⟩ => ⟨eraseIso f⟩⟩
  have h : Nonempty (restore (erase G) ≃g restore (erase H)) := ⟨restoreIso f⟩
  rwa [restore_erase L E I,restore_erase K F J] at h

section Formulas

variable {α : Type} {n : ℕ}

noncomputable def common (x y : α) : lang.Formula α :=
  Formula.iExs Unit (edge (.inl x) (.inr ()) ⊓ edge (.inl y) (.inr ()))

theorem realize_common (G : SimpleGraph V) (a : α → V) (x y : α) :
    letI := model G
    (common x y).Realize a ↔ ∃ z, G.Adj (a x) z ∧ G.Adj (a y) z := by
  simp only [common, Formula.realize_iExs, Formula.realize_inf, realize_edge,
    Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨f,h⟩ => ⟨f (),h⟩,fun ⟨z,h⟩ => ⟨fun _ => z,h⟩⟩

noncomputable def centerFormula (x : α) : lang.Formula α :=
  Formula.iExs Unit ((eq (.inl x) (.inr ())).not ⊓
    ((edge (.inl x) (.inr ())).not ⊓ (common (.inl x) (.inr ())).not))

theorem realize_center (G : SimpleGraph V) (a : α → V) (x : α) :
    letI := model G
    (centerFormula x).Realize a ↔ Center G (a x) := by
  simp only [centerFormula, Formula.realize_iExs, Formula.realize_inf, Formula.realize_not,
    realize_eq, realize_edge, realize_common, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨f,h⟩ => ⟨f (),h⟩,fun ⟨z,h⟩ => ⟨fun _ => z,h⟩⟩

noncomputable def pairFormula (x y : α) : lang.Formula α :=
  (eq x y).not ⊓ (common x y ⊓ Formula.iAlls (Fin 2)
    (((edge (.inl x) (.inr 0) ⊓ edge (.inl y) (.inr 0)) ⊓
      (edge (.inl x) (.inr 1) ⊓ edge (.inl y) (.inr 1))).imp (eq (.inr 0) (.inr 1))))

theorem realize_pair (G : SimpleGraph V) (a : α → V) (x y : α) :
    letI := model G
    (pairFormula x y).Realize a ↔ Pair G (a x) (a y) := by
  simp only [pairFormula, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_not, realize_eq, realize_edge, realize_common, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨ne,⟨z,h⟩,u⟩
    exact ⟨ne,z,h,fun w hw => u ![w,z] ⟨hw,h⟩⟩
  · rintro ⟨ne,h⟩
    exact ⟨ne,h.exists,fun _ e => h.unique e.1 e.2⟩

noncomputable def eraseFormula : lang.Formula (Fin 2) :=
  edge 0 1 ⊓ (Formula.iExs Unit (T2.center (.inr ()) ⊓
    (edge (.inr ()) (.inl 0) ⊓ edge (.inr ()) (.inl 1)))).not

noncomputable def restoreFormula : lang.Formula (Fin 2) :=
  edge 0 1 ⊔ pairFormula 0 1

theorem realize_erase (G : SimpleGraph V) (a : Fin 2 → V) :
    letI := model G
    eraseFormula.Realize a ↔ (erase G).Adj (a 0) (a 1) := by
  simp only [eraseFormula,Formula.realize_inf,Formula.realize_not,Formula.realize_iExs,
    T2.realize_center,realize_edge,Sum.elim_inl,Sum.elim_inr]
  exact and_congr Iff.rfl (not_congr
    ⟨fun ⟨f,h⟩ => ⟨f (),h⟩,fun ⟨z,h⟩ => ⟨fun _ => z,h⟩⟩)

theorem realize_restore (G : SimpleGraph V) (a : Fin 2 → V) :
    letI := model G
    restoreFormula.Realize a ↔ (restore G).Adj (a 0) (a 1) := by
  let _ := model G
  rw [restoreFormula,Formula.realize_sup,realize_edge,realize_pair]
  rfl

def arg : lang.Term α → α
  | .var a => a
  | .func f _ => nomatch f

private theorem arg_eq (G : SimpleGraph V) (a : α → V) (t : lang.Term α) :
    letI := model G
    t.realize a = a (arg t) := by
  cases t with
  | var => rfl
  | func f => nomatch f

noncomputable def translate (atom : lang.Formula (Fin 2)) :
    {n : ℕ} → lang.BoundedFormula α n → lang.Formula (α ⊕ Fin n)
  | _, .falsum => ⊥
  | _, .equal t s => eq (arg t) (arg s)
  | _, .rel Rel.adj t => Formula.relabel (arg ∘ t) atom
  | _, .imp φ ψ => (translate atom φ).imp (translate atom ψ)
  | _, .all φ => Formula.iAlls Unit (Formula.relabel T2.next (translate atom φ))

theorem realize_translate (G K : SimpleGraph V) (atom : lang.Formula (Fin 2))
    (ha : ∀ v : Fin 2 → V, letI := model G; atom.Realize v ↔ K.Adj (v 0) (v 1))
    (φ : lang.BoundedFormula α n)
    (a : α → V) (z : Fin n → V) :
    (letI := model G; (translate atom φ).Realize (Sum.elim a z)) ↔
      (letI := model K; φ.Realize a z) := by
  let _ := model G
  induction φ with
  | falsum => exact Iff.rfl
  | equal t s =>
    simp only [translate,realize_eq,BoundedFormula.Realize,arg_eq]
  | rel R t =>
    cases R
    rw [translate,Formula.realize_relabel,ha]
    simp only [BoundedFormula.Realize,arg_eq]
    rfl
  | imp _ _ i j => exact imp_congr (i z) (j z)
  | all φ ih =>
    simp only [translate,Formula.realize_iAlls,BoundedFormula.realize_all]
    have e (w : Unit → V) :
        Sum.elim (Sum.elim a z) w ∘ T2.next = Sum.elim a (Fin.snoc z (w ())) := by
      funext i
      rcases i with i|i
      · rfl
      · cases i using Fin.lastCases <;> simp [T2.next]
    simp only [Formula.realize_relabel,e,ih]
    exact ⟨fun h x => h (fun _ => x),fun h w => h (w ())⟩

noncomputable def readWith (atom : lang.Formula (Fin 2)) (φ : lang.Formula α) : lang.Formula α :=
  Formula.relabel (Sum.elim id Fin.elim0) (translate atom φ)

theorem realize_readWith (G K : SimpleGraph V) (atom : lang.Formula (Fin 2))
    (ha : ∀ v : Fin 2 → V, letI := model G; atom.Realize v ↔ K.Adj (v 0) (v 1))
    (φ : lang.Formula α) (a : α → V) :
    (letI := model G; (readWith atom φ).Realize a) ↔
      (letI := model K; φ.Realize a) := by
  let _ := model G
  rw [readWith,Formula.realize_relabel]
  have e : a ∘ Sum.elim id Fin.elim0 = Sum.elim a (default : Fin 0 → V) := by
    funext i
    rcases i with i|i
    · rfl
    · exact Fin.elim0 i
  rw [e]
  exact realize_translate G K atom ha φ a default

noncomputable def readBack (φ : lang.Formula α) := readWith restoreFormula φ
noncomputable def readForward (φ : lang.Formula α) := readWith eraseFormula φ

theorem realize_readBack (G : SimpleGraph V) (φ : lang.Formula α) (a : α → V) :
    (letI := model G; (readBack φ).Realize a) ↔
      (letI := model (restore G); φ.Realize a) :=
  realize_readWith G (restore G) _ (realize_restore G) φ a

theorem realize_readForward (G : SimpleGraph V) (φ : lang.Formula α) (a : α → V) :
    (letI := model G; (readForward φ).Realize a) ↔
      (letI := model (erase G); φ.Realize a) :=
  realize_readWith G (erase G) _ (realize_erase G) φ a

end Formulas

/-- Forbid any mismatch between the input graph and erasure after restoration. -/
noncomputable def fixed : lang.Sentence :=
  BoundedFormula.alls (BoundedFormula.relabel Sum.inr
    ((readBack eraseFormula).iff (edge 0 1)))

theorem realize_fixed (G : SimpleGraph V) :
    letI := model G
    V ⊨ fixed ↔ erase (restore G) = G := by
  let _ := model G
  rw [fixed,Sentence.Realize,BoundedFormula.realize_alls]
  simp only [Formula.realize_relabel_sumInr,Formula.realize_iff,realize_readBack,
    realize_erase,realize_edge]
  constructor
  · intro h
    ext x y
    exact h ![x,y]
  · intro e
    rw [e]
    exact fun _ => Iff.rfl

noncomputable def theory (T : lang.Theory) : lang.Theory :=
  simpleAxioms ∪ ({fixed} ∪ readBack '' T)

def Satisfies (G : SimpleGraph V) (T : lang.Theory) : Prop :=
  letI := model G
  V ⊨ T

theorem model_iff (T : lang.Theory) (G : SimpleGraph V) :
    Satisfies G (theory T) ↔ erase (restore G) = G ∧ Satisfies (restore G) T := by
  let _ := model G
  have tr (φ : lang.Sentence) :
      (V ⊨ readBack φ) ↔ (letI := model (restore G); V ⊨ φ) :=
    realize_readBack G φ default
  unfold Satisfies
  rw [theory,Theory.model_union_iff,and_iff_right (model_simpleAxioms G),
    Theory.model_union_iff]
  simp only [Theory.model_iff,Set.mem_singleton_iff,forall_eq,realize_fixed,Set.forall_mem_image,tr]

/-- The hypotheses needed of the original graph theory in each cardinality. -/
def Good (G : SimpleGraph V) : Prop := Laws G ∧ SparseExtension G ∧ Rich G

theorem models_are_graphs (T : lang.Theory) (V : Type) [M : lang.Structure V]
    (h : V ⊨ theory T) : ∃ G : SimpleGraph V, model G = M ∧
      Satisfies (restore G) T ∧ erase (restore G) = G := by
  obtain ⟨G,e⟩ := exists_graph_model V (h.mono (Set.subset_union_left (s := simpleAxioms)))
  subst M
  exact ⟨G,rfl,((model_iff T G).mp h).symm⟩

theorem erased_model_iff (T : lang.Theory) (h : Good G) :
    Satisfies (erase G) (theory T) ↔ Satisfies G T := by
  rw [model_iff,restore_erase h.1 h.2.1 h.2.2]
  exact and_iff_right rfl

/-- The bijection on labelled models keeps the carrier unchanged. -/
def modelEquiv (T : lang.Theory) (V : Type)
    (good : ∀ G : SimpleGraph V, Satisfies G T → Good G) :
    {G : SimpleGraph V // Satisfies G T} ≃ {G : SimpleGraph V // Satisfies G (theory T)} where
  toFun G := ⟨erase G.val,(erased_model_iff T (good _ G.property)).mpr G.property⟩
  invFun H := ⟨restore H.val,((model_iff T _).mp H.property).2⟩
  left_inv G := by
    obtain ⟨l,e,i⟩ := good _ G.property
    exact Subtype.ext (restore_erase l e i)
  right_inv H := Subtype.ext ((model_iff T _).mp H.property).1

/-- Isomorphism classes of graph models on a fixed carrier. -/
def isoSetoid (T : lang.Theory) (V : Type) : Setoid {G : SimpleGraph V // Satisfies G T} where
  r G H := Nonempty (G.val ≃g H.val)
  iseqv := {
    refl := fun _ => ⟨SimpleGraph.Iso.refl⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩ }

/-- No countability or saturation assumption on the carrier. -/
noncomputable def spectrumEquiv (T : lang.Theory) (V : Type)
    (good : ∀ G : SimpleGraph V, Satisfies G T → Good G) :
    Quotient (isoSetoid T V) ≃ Quotient (isoSetoid (theory T) V) :=
  Quotient.congr (modelEquiv T V good) fun G H => by
    obtain ⟨l,e,i⟩ := good _ G.property
    obtain ⟨k,f,j⟩ := good _ H.property
    exact (iso_iff l e i k f j).symm

theorem image_iff (T : lang.Theory) (good : ∀ G : SimpleGraph V, Satisfies G T → Good G) :
    Satisfies G (theory T) ↔ ∃ F : SimpleGraph V, Satisfies F T ∧ erase F = G := by
  constructor
  · intro h
    exact ⟨restore G,((model_iff T G).mp h).symm⟩
  · rintro ⟨F,h,rfl⟩
    exact (erased_model_iff T (good _ h)).mpr h

section Triangle

variable {A : Language.{0,0}} [∀ n, Countable (A.Relations n)] [A.IsRelational]
  (S : A.Theory) (large : ∀ (X : Type) [A.Structure X], X ⊨ S → Infinite X)

include large in
theorem good_triangle (G : SimpleGraph V) (h : Satisfies G (TriangleGraph.theory S)) :
    Good G := by
  let _ := model G
  have law := (TriangleGraph.model_iff S G).mp h
  let _ := T2.decode A G
  have inf := large _ (decode_model S G h).1
  exact ⟨law.1,law.2.2.sparse,Set.infinite_coe_iff.mp inf⟩

/-- A spectrum equivalence for the original triangle coding and the
triangle-free theory, at every carrier size. -/
noncomputable def triangleSpectrum (V : Type) (inf : ∀ (X : Type) [A.Structure X], X ⊨ S → Infinite X) :
    Quotient (isoSetoid (TriangleGraph.theory S) V) ≃
      Quotient (isoSetoid (theory (TriangleGraph.theory S)) V) :=
  spectrumEquiv _ V (good_triangle S inf)

end Triangle

section Age

variable (G : SimpleGraph V) (H : SimpleGraph W) (L : Laws G) (E : SparseExtension G)
  (I : Rich G) (free : ∀ x y z, ¬ Tri H x y z)

include L E I free

private theorem finite_copy (D : Set W) (fin : D.Finite) :
    ∃ f : W → V, (∀ x ∈ D, Tip G (f x)) ∧ Set.InjOn f D ∧
      ∀ x ∈ D, ∀ y ∈ D, (G.Adj (f x) (f y) ↔ H.Adj x y) ∧
        ((erase G).Adj (f x) (f y) ↔ H.Adj x y) := by
  classical
  induction D, fin using Set.Finite.induction_on with
  | empty =>
    obtain ⟨o,_⟩ := Set.Infinite.nonempty I
    exact ⟨fun _ => o,by simp,Set.injOn_empty _,by simp⟩
  | @insert x D hx fin ih =>
    obtain ⟨f,tips,inj,adj⟩ := ih
    let A := f '' {y ∈ D | H.Adj x y}
    have allTips : ∀ z ∈ f '' D, Tip G z := by
      rintro _ ⟨y,hy,rfl⟩
      exact tips y hy
    have sub : A ⊆ f '' D := Set.image_mono (Set.sep_subset _ _)
    have ind : Independent G A := by
      rintro _ ⟨a,⟨ha,xa⟩,rfl⟩ _ ⟨b,⟨hb,xb⟩,rfl⟩ ab
      exact free x a b ⟨xa,xb,(adj a ha b hb).1.mp ab⟩
    obtain ⟨o,ho,fr⟩ := fresh_owner L I (fin.image f) allTips
    obtain ⟨u,_,t,nu,_,edges⟩ := E o ho _ A (fin.image f) allTips sub ind
      (fun a ha => fr a (sub ha))
    have cross (y) (hy : y ∈ D) :
        (G.Adj u (f y) ↔ H.Adj x y) ∧ ((erase G).Adj u (f y) ↔ H.Adj x y) := by
      have fy := Set.mem_image_of_mem f hy
      have a : G.Adj u (f y) ↔ H.Adj x y := by
        rw [(edges _ fy).1]
        refine ⟨?_,fun e => ⟨y,⟨hy,e⟩,rfl⟩⟩
        rintro ⟨b,⟨hb,e⟩,eq⟩
        exact inj hb hy eq ▸ e
      exact ⟨a,fun e => a.mp e.1,fun e => foreign_adj L ho t.1 (fr _ fy) (a.mpr e)⟩
    let g := Function.update f x u
    have gx : g x = u := Function.update_self ..
    have gd (y) (hy : y ∈ D) : g y = f y :=
      Function.update_of_ne (fun e : y = x => hx (e ▸ hy)) _ _
    refine ⟨g,?_,?_,?_⟩
    · rintro y (rfl|hy)
      · rw [gx]
        exact owner_neighbor L ho t.1
      · rw [gd y hy]
        exact tips _ hy
    · rintro y (rfl|hy) z (rfl|hz) eq
      · rfl
      · rw [gx,gd z hz] at eq
        exact (nu ⟨z,hz,eq.symm⟩).elim
      · rw [gx,gd y hy] at eq
        exact (nu ⟨y,hy,eq⟩).elim
      · rw [gd y hy,gd z hz] at eq
        exact inj hy hz eq
    · rintro y (rfl|hy) z (rfl|hz)
      · simp
      · rw [gx,gd z hz]
        exact cross _ hz
      · rw [gx,gd y hy,G.adj_comm (f y), (erase G).adj_comm (f y),H.adj_comm y]
        exact cross _ hy
      · rw [gd y hy,gd z hz]
        exact adj y hy z hz

/-- The erased graph contains every finite triangle-free graph as an
induced subgraph. The construction uses a fresh fibre at each step. -/
theorem finite_embedding [Finite W] : Nonempty (H ↪g erase G) := by
  obtain ⟨f,_,inj,adj⟩ := finite_copy G H L E I free Set.univ Set.finite_univ
  exact ⟨⟨⟨f,Set.injOn_univ.mp inj⟩,fun {x y} => (adj x trivial y trivial).2⟩⟩

end Age

private theorem model_inj : Function.Injective (model (V := V)) := by
  intro J K eq
  ext x y
  exact Iff.of_eq (congrArg (fun M : lang.Structure V => M.RelMap adj ![x,y]) eq)

/-- An arbitrary structure in the erased theory has a unique expansion
back to a graph model of the original theory on that very carrier. -/
theorem unique_expansion (T : lang.Theory)
    (good : ∀ G : SimpleGraph V, Satisfies G T → Good G) [M : lang.Structure V]
    (h : V ⊨ theory T) : ∃! G : SimpleGraph V, Satisfies G T ∧ model (erase G) = M := by
  obtain ⟨J,e,s,t⟩ := models_are_graphs T V h
  refine ⟨restore J,⟨s,by rw [t,e]⟩,?_⟩
  rintro K ⟨hk,eq⟩
  have a : erase K = J := model_inj (eq.trans e.symm)
  obtain ⟨l,b,i⟩ := good K hk
  rw [← a,restore_erase l b i]

/-- The erased theory has exactly the finite induced subgraphs of H₃. -/
theorem age (T : lang.Theory) (good : ∀ G : SimpleGraph V, Satisfies G T → Good G)
    (h : Satisfies G (theory T)) [Finite W] (H : SimpleGraph W) :
    Nonempty (H ↪g G) ↔ ∀ x y z, ¬ Tri H x y z := by
  obtain ⟨F,hF,rfl⟩ := (image_iff T good).mp h
  obtain ⟨l,e,i⟩ := good _ hF
  refine ⟨?_,fun free => finite_embedding F H l e i free⟩
  rintro ⟨f⟩ x y z t
  exact triangle_free l (f x) (f y) (f z)
    ⟨f.map_rel_iff.mpr t.1,f.map_rel_iff.mpr t.2.1,f.map_rel_iff.mpr t.2.2⟩

/-- Distinct centers obstruct the Henson extension property internally. -/
theorem not_henson (h : Good G) : ¬ HensonExtension (erase G) Set.univ := by
  intro ext
  obtain ⟨o,ho,p,hp,ne⟩ := Set.Infinite.nontrivial h.2.2
  have ind : Independent (erase G) {o,p} := by
    have a : ¬ (erase G).Adj o p := fun e => owners_nonadjacent h.1 ho hp e.1
    intro x hx y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (erase G).irrefl
    · exact a
    · exact fun e => a e.symm
    · exact (erase G).irrefl
  obtain ⟨x,_,_,adj,_⟩ := ext {o,p} ∅ ((Set.finite_singleton p).insert o)
    Set.finite_empty (Set.subset_univ _) (Set.empty_subset _) (Set.disjoint_empty _) ind
  exact ne (owner_unique h.1 hp ho (adj p (by simp)).1.symm (adj o (by simp)).1.symm)

end VCSimpler.FO.TriangleGraph.Erasure
