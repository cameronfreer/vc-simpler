module

public import VCSimpler.FO.AuxiliaryFiniteGraphAgeOrder
public import VCSimpler.FO.AuxiliaryAllSystemsBranch
public import VCSimpler.FO.AuxiliaryAgeEmbeddings

/-! # A single finite diagram with marks read from a path -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FiniteGraphAge

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction Construction

variable {A M E : Type} {h : ℕ}

/-- The retained part of a certificate. The path is used only below h. -/
structure Chart (h : ℕ) (A : Type) where
  pos : 0 < h
  D : Diagram A
  stock : D.symbols = unmarkedSymbols h
  laws : letI := D.model; FiniteLaws h A MapBlockLaws
  keep : letI := D.model; ∀ x : A, Retained h x
  path : ℕ → A
  node : letI := D.model; ∀ i < h, Node i (path i)
  parent : letI := D.model; ∀ i, i+1 < h → Parent i (path (i+1)) (path i)

namespace Chart

variable (d : Chart h A)

def ball (i : ℕ) (x : A) : Prop :=
  letI := d.D.model
  ∃ t, Threshold (i+1) t ∧ NodeBall i (d.path i) t x

@[instance_reducible] noncomputable def markedModel : lang.Structure A :=
  letI := d.D.model
  Paint.model d.ball

/-- The right summand consists of distinct extra points in no retained sort.
All relations on tuples meeting that summand are false. -/
def Reads {k : ℕ} (s : lang.Relations k) (x : Fin k → A ⊕ E) : Prop :=
  ∃ y : Fin k → A, x = Sum.inl ∘ y ∧ d.markedModel.RelMap s y

variable [lang.Structure M]

/-- The finite path may be prescribed by choosing marks on the ambient reduct. -/
theorem realize [Finite A] (L : Laws M) :
    ∃ (S : lang.Structure M) (g : A → M), @Laws M S ∧ @Diagram.Matches A M S d.D g ∧
      ∀ i < h, @Marked M S i (g (d.path i)) := by
  let _ := d.D.model
  obtain ⟨g,m⟩ := realize_unmarked d.pos d.laws d.keep L
  have mg : d.D.Matches g := by rw [d.D.eq_restriction_id d.stock]; exact m
  have same := eq_diagram d.stock mg
  have n (i) (hi : i < h) : Node i (g (d.path i)) := by
    have a := d.node i hi
    rw [same] at a
    exact ((node_iff h g i _).mp a).2
  have par (i) (hi : i+1 < h) : Parent i (g (d.path (i+1))) (g (d.path i)) := by
    have a := d.parent i hi
    rw [same] at a
    exact ((parent_iff h g i _ _).mp a).2
  have pos := d.pos
  obtain ⟨p,b,last⟩ := L.nodes.branch_through (AgeProof.children L) (n (h-1) (by omega))
  let C := L.reduct.branchMarks p
  refine ⟨Paint.model C,g,L.reduct.paint_branch b,(Paint.match_iff C _ d.stock g).mpr mg,?_⟩
  intro i hi
  have eq : p i = g (d.path i) := by
    have le : i ≤ h-1 := by omega
    clear hi
    induction le using Nat.decreasingInduction with
    | self => exact last
    | of_succ j hj ih =>
      have prev := par j (by omega)
      rw [← ih] at prev
      exact (L.nodes.parent j _ (b.node _)).unique (b.parent j) prev
  rw [← eq, Paint.marked]
  exact ⟨b.node i,.inl rfl⟩

open UnsignedCode in
private theorem splitSymbol (s : Σ k, lang.Relations k) (hs : s.2.val.1 ≤ h) :
    s ∈ unmarkedSymbols h ∨ ∃ i < h, s = ⟨1,markSymbol i⟩ := by
  rw [mem_unmarkedSymbols]
  rcases s with ⟨_,⟨⟨i,r⟩,rfl⟩⟩
  change i ≤ h at hs
  by_cases ok : Unmarked i r
  · exact .inl ⟨hs,ok⟩
  right
  match i with
  | 0 => exact (ok trivial).elim
  | 1 =>
    obtain rfl : r = Level.marked := not_not.mp ok
    exact ⟨0,hs,rfl⟩
  | i+2 =>
    obtain rfl : r = Sum.inl Level.marked := not_not.mp ok
    exact ⟨i+1,hs,rfl⟩

private theorem atom (L : Laws M) {g : A → M} (mg : d.D.Matches g)
    (marks : ∀ i < h, Marked i (g (d.path i))) (s : Σ k, lang.Relations k)
    (hs : s.2.val.1 ≤ h) (x : Fin s.1 → A) :
    RelMap s.2 (g ∘ x) ↔ d.markedModel.RelMap s.2 x := by
  let _ := d.D.model
  rcases splitSymbol s hs with ok | ⟨i,hi,rfl⟩
  · have m : @Diagram.Matches A A d.markedModel d.D id :=
      (Paint.match_iff d.ball _ d.stock id).mpr d.D.matches_id
    let a : {s // s ∈ d.D.symbols} := ⟨s,d.stock.symm ▸ ok⟩
    exact (mg.2 a x).trans (m.2 a x).symm
  have cl := (matched_iff L d.stock mg).mp d.laws
  have e : Marked i (g (x 0)) ↔ d.ball i (x 0) := by
    unfold ball
    rw [eq_diagram d.stock mg]
    exact marked_iff L.toLocalLaws mg.1 cl hi (marks i hi) _
  change RelMap (markSymbol i) (g ∘ x) ↔ d.markedModel.RelMap (markSymbol i) x
  rw [show g ∘ x = ![g (x 0)] by funext j; fin_cases j; rfl,
    show x = ![x 0] by funext j; fin_cases j; rfl]
  exact e.trans (Paint.marked d.ball i _).symm

theorem reads_iff (L : Laws M) {g : A → M} (mg : d.D.Matches g)
    (marks : ∀ i < h, Marked i (g (d.path i))) {a : E → A ⊕ E} {e : E → M}
    (agree : ∀ x y, a x = Sum.inl y → e x = g y)
    (live : ∀ x, Retained h (e x) → ∃ y, a x = Sum.inl y)
    {k : ℕ} (s : lang.Relations k) (hs : s.val.1 ≤ h) (x : Fin k → E) :
    RelMap s (e ∘ x) ↔ d.Reads s (a ∘ x) := by
  constructor
  · intro r
    choose y hy using fun i => live (x i) (FiniteIso.retained_of_rel L s hs _ r i)
    refine ⟨y,funext hy,(d.atom L mg marks ⟨k,s⟩ hs y).mp ?_⟩
    rwa [← show e ∘ x = g ∘ y from funext fun i => agree _ _ (hy i)]
  · rintro ⟨y,eq,r⟩
    rw [show e ∘ x = g ∘ y from funext fun i => agree _ _ (congrFun eq i)]
    exact (d.atom L mg marks ⟨k,s⟩ hs y).mpr r

/-- Include the untyped parameters by choosing distinct points above the cut. -/
theorem realize_indices [Finite A] [Finite E] (L : Laws M) (a : E ↪ A ⊕ E) :
    ∃ (S : lang.Structure M) (e : E ↪ M), @Laws M S ∧
      ∀ {k} (s : lang.Relations k), s.val.1 ≤ h → ∀ x : Fin k → E,
        S.RelMap s (e ∘ x) ↔ d.Reads s (a ∘ x) := by
  obtain ⟨S,g,l,mg,mark⟩ := d.realize L
  let _ := S
  have keep (y : A) : Retained h (g y) := by
    have ky := d.keep y
    rw [eq_diagram d.stock mg] at ky
    exact (retained_iff h g y).mp ky
  let F := {x : M // ¬ Retained h x}
  let : Infinite F := FiniteIso.infinite_free l h
  obtain ⟨j,inj⟩ := Countable.exists_injective_nat E
  let u : E ↪ F := (⟨j,inj⟩ : E ↪ ℕ).trans (Infinite.natEmbedding F)
  let v : A ⊕ E → M := Sum.elim g (Subtype.val ∘ u)
  have ne (y : A) (x : E) : g y ≠ (u x).val := fun eq => (u x).property (eq ▸ keep y)
  have iv : Function.Injective v := by
    rintro (y|x) (z|w) eq
    · exact congrArg Sum.inl (mg.1 eq)
    · exact (ne y w eq).elim
    · exact (ne z x eq.symm).elim
    · exact congrArg Sum.inr (u.injective (Subtype.ext eq))
  refine ⟨S,a.trans ⟨v,iv⟩,l,?_⟩
  intro k s hs x
  apply d.reads_iff l mg mark (e := v ∘ a) (a := a) _ _ s hs x
  · exact fun _ _ eq => congrArg v eq
  · intro z
    unfold Function.comp
    cases a z with
    | inl y => exact fun _ => ⟨y,rfl⟩
    | inr w => exact fun hw => ((u w).property hw).elim

end Chart

/-- One marked closure suffices for all literals on the given finite set. -/
theorem extract [Finite E] [lang.Structure M] (L : Laws M) (pos : 0 < h) (e : E ↪ M) :
    ∃ (A : Type) (_ : Finite A) (d : Chart h A) (a : E ↪ A ⊕ E),
      ∀ {k} (s : lang.Relations k), s.val.1 ≤ h → ∀ x : Fin k → E,
        RelMap s (e ∘ x) ↔ d.Reads s (a ∘ x) := by
  classical
  let T := Set.range e ∩ {x : M | Retained h x}
  have fin : T.Finite := (Set.finite_range e).subset Set.inter_subset_left
  obtain ⟨D,p,fd,sub,_,path,laws,keep,node,par,_⟩ :=
    finite_marked_closure ((model_iff M).mpr L) pos fin (fun _ hx => hx.2)
  let d : Chart h D := ⟨pos,diagram h Subtype.val,rfl,laws,keep,p,node,par⟩
  let a (x : E) : D ⊕ E := if hx : e x ∈ D then .inl ⟨e x,hx⟩ else .inr x
  have inj : Function.Injective a := by
    intro x y eq
    unfold a at eq
    split_ifs at eq
    · exact e.injective (congrArg Subtype.val (Sum.inl.inj eq))
    · exact Sum.inr.inj eq
  have mg : d.D.Matches (Subtype.val : D → M) := diagram_matches _ _ Subtype.val_injective
  refine ⟨D,fd.to_subtype,d,⟨a,inj⟩,?_⟩
  intro k s hs x
  apply d.reads_iff L mg (fun i hi => path.marked i (by omega)) (a := a) (e := e) _ _ s hs x
  · intro i y eq
    unfold a at eq
    split at eq
    · exact congrArg Subtype.val (Sum.inl.inj eq)
    · cases eq
  · intro i hi
    have he := sub (show e i ∈ T from ⟨Set.mem_range_self _,hi⟩)
    exact ⟨⟨e i,he⟩,dite_eq_left he⟩

end VCSimpler.FO.Auxiliary.FiniteGraphAge
