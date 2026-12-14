module

public import VCSimpler.FO.AuxiliaryFiniteIso

/-! # Permutations of the finite reducts

Above the last retained threshold, two order points have identical
relations to a path and its named order values. The finite-level
extension theorem turns this observation into an automorphism of the
whole reduct. It also permits a prescribed permutation of the omitted
elements.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Cofinal

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction

variable {M : Type} [lang.Structure M] {h : ℕ}

/-- Preservation of all relations through the indicated stock, including marks. -/
def Preserves (h : ℕ) (f : M ≃ M) : Prop :=
  ∀ {k} (s : lang.Relations k), s.val.1 ≤ h →
    ∀ a : Fin k → M, RelMap s (f ∘ a) ↔ RelMap s a

private theorem base (L : Laws M) (h : ℕ) :
    ∃ D : Set M, D.Finite ∧ ClosedThrough h D ∧ (∀ x ∈ D, Retained h x) ∧
      (∀ i < h, ∃ x ∈ D, Marked i x) ∧
      (∀ x ∈ D, InOrder x → ∃ i ≤ h, x = L.order.value i) ∧
      ∀ x, InOrder x → ClosedThrough h (insert x D) := by
  obtain ⟨p,path⟩ := exists_markedThrough L.nodes L.marks (h-1)
  let O := Set.range (fun i : Fin (h+1) => L.order.value i.val)
  let Z := Set.range (fun i : Fin h => p i.val)
  let D := O ∪ Z
  have nd (j : Fin h) : Node j.val (p j.val) :=
    L.marks.typed _ _ (path.marked _ (by omega))
  have shape (x) (hx : x ∈ D) : InOrder x ∨ x ∈ Z := by
    rcases hx with ⟨i,rfl⟩ | hx
    · exact .inl (L.order.value_mem _)
    · exact .inr hx
  have closed {S : Set M} (sub : D ⊆ S) (only : ∀ x ∈ S, InOrder x ∨ x ∈ Z) :
      ClosedThrough h S := by
    have node (i x) (hx : x ∈ S) (nx : Node i x) : x = p i := by
      obtain ⟨j,rfl⟩ := (only x hx).resolve_left
        (L.order.disjoint (.nodes i) .order (by simp) x nx)
      have eq : i = j.val := by
        by_contra ne
        exact L.order.disjoint (.nodes i) (.nodes j.val) (by simpa using ne) _ nx (nd j)
      exact congrArg p eq.symm
    have no (i x) (hx : x ∈ S) : ¬ Vertex i x := by
      rcases only x hx with a | ⟨j,rfl⟩
      · exact L.order.disjoint .order (.vertices i) (by simp) x a
      · exact L.order.disjoint (.nodes j.val) (.vertices i) (by simp) _ (nd j)
    constructor
    · intro i hi x hx y par
      have n := (L.nodes.parent_typed _ _ _ par).1
      have eq := node _ _ hx n
      subst x
      have val := (L.nodes.parent i _ n).unique (path.parent i (by omega)) par
      exact sub (.inr ⟨⟨i,by omega⟩,val⟩)
    · intro n nz _ z _ a ha y tr
      obtain ⟨_,_,_,input,_⟩ := (L.maps n).typed _ _ _ tr
      let j : Fin (width n) := ⟨0,Nat.mul_pos (NeZero.pos n) (Nat.factorial_pos _)⟩
      exact (no _ _ (ha (Set.mem_range_self j)) (input.2.1 j)).elim
    · intro i hi t ht
      exact sub (.inl ⟨⟨i,by omega⟩,((L.order.threshold_iff _ _).mp ht).symm⟩)
    · intro i _ x hx y hy t s
      obtain ⟨a,b,ne,_⟩ := L.nodes.similarity_typed _ _ _ _ s
      exact (ne ((node _ x hx a).trans (node _ y hy b).symm)).elim
    · intro i _ x hx y _ u w
      exact (no _ x hx (L.weights.typed _ _ _ _ w).1).elim
  refine ⟨D,(Set.finite_range _).union (Set.finite_range _),closed Set.Subset.rfl shape,
    ?_,?_,?_,?_⟩
  · intro x hx
    rcases shape _ hx with o | ⟨j,rfl⟩
    · exact .inl o
    · exact .inr (.inl ⟨_,j.isLt,nd j⟩)
  · intro i hi
    exact ⟨p i,.inr ⟨⟨i,hi⟩,rfl⟩,path.marked _ (by omega)⟩
  · rintro _ (⟨i,rfl⟩|⟨j,rfl⟩) o
    · exact ⟨i.val,Nat.le_of_lt_succ i.isLt,rfl⟩
    · exact (L.order.disjoint (.nodes j.val) .order (by simp) _ (nd j) o).elim
  · intro x hx
    apply closed (Set.subset_insert x D)
    rintro _ (rfl | m)
    · exact .inl hx
    · exact shape _ m

/-- Any two order points above the last named constant are conjugate
in the finite reduct. The map can fix every omitted element. -/
theorem move [Countable M] (L : Laws M) (pos : 0 < h) {x y : M}
    (hx : Below (L.order.value h) x) (hy : Below (L.order.value h) y) :
    ∃ f : M ≃ M, Preserves h f ∧ f x = y ∧ ∀ z, ¬ Retained h z → f z = z := by
  classical
  obtain ⟨D,fin,cl,keep,marks,orders,add⟩ := base L h
  have ox := (L.order.typed _ _ hx).2
  have oy := (L.order.typed _ _ hy).2
  have low {a z} (ha : a ∈ D) (o : InOrder a) (hi : Below (L.order.value h) z) :
      Below a z := by
    obtain ⟨i,le,rfl⟩ := orders _ ha o
    rcases le.eq_or_lt with rfl|lt
    · exact hi
    · exact L.order.trans _ _ _ (L.order.value_lt lt) hi
  have fresh {z} (hi : Below (L.order.value h) z) : z ∉ D :=
    fun hz => L.order.irrefl z (low hz (L.order.typed _ _ hi).2 hi)
  let Q := insert x D
  let f : Q → M := Equiv.swap x y ∘ Subtype.val
  have old (a : Q) (ha : a.val ∈ D) : f a = a.val :=
    Equiv.swap_apply_of_ne_of_ne (fun eq => fresh hx (eq ▸ ha)) (fun eq => fresh hy (eq ▸ ha))
  have atX (a : Q) (ha : a.val = x) : f a = y := by simp [f,ha]
  have ord (a : Q) : InOrder (f a) ↔ InOrder a.val := by
    rcases a.property with eq | m
    · rw [atX _ eq,eq]
      exact iff_of_true oy ox
    · rw [old a m]
  have lt (a b : Q) : Below (f a) (f b) ↔ Below a.val b.val := by
    rcases a.property with ax | ha <;> rcases b.property with bx | hb
    · rw [atX _ ax,atX _ bx,ax,bx]
      exact iff_of_false (L.order.irrefl _) (L.order.irrefl _)
    · rw [atX _ ax,old b hb,ax]
      have no {z} (hi : Below (L.order.value h) z) (t : Below z b.val) : False :=
        L.order.irrefl _ (L.order.trans _ _ _ t (low hb (L.order.typed _ _ t).2 hi))
      exact iff_of_false (no hy) (no hx)
    · rw [old a ha,atX _ bx,bx]
      exact ⟨fun t => low ha (L.order.typed _ _ t).1 hx,
        fun t => low ha (L.order.typed _ _ t).1 hy⟩
    · rw [old a ha,old b hb]
  have inj : Function.Injective f := (Equiv.swap x y).injective.comp Subtype.val_injective
  have m : (diagram h (Subtype.val : Q → M)).Matches f := by
    refine match_add_orders (L.finiteLaws_through _) L (Set.subset_insert x D) cl ?_
      (diagram_matches _ _ Subtype.val_injective) (fun a => old _ a.property) inj ord lt
    rintro _ (rfl | m)
    · exact .inr ox
    · exact .inl m
  have same := eq_diagram rfl m
  have k (a : Q) : Retained h a.val :=
    a.property.elim (fun eq => .inl (eq.symm ▸ ox)) (keep _)
  have cq := add x ox
  let u : FiniteIso.Match h M M := {
    ι := Q
    fin := (fin.insert x).to_subtype
    a := Subtype.val
    b := f
    ia := Subtype.val_injective
    ib := inj
    ca := by rw [Subtype.range_val]; exact cq
    cb := closed_range_of_match (L.finiteLaws_through _) L cq m
    ka := k
    kb := fun a => by
      rw [← retained_iff _ f a,← same]
      exact (retained_iff _ _ _).mpr (k a)
    same := same
    marks := fun i hi => by
      obtain ⟨a,ha,ma⟩ := marks i hi
      let j : Q := ⟨a,.inr ha⟩
      exact ⟨j,ma,show Marked i (f j) by rw [old j ha]; exact ma⟩ }
  obtain ⟨g,mg,ag,free⟩ := u.extend L L pos (Equiv.refl _)
  let j : Q := ⟨x,.inl rfl⟩
  exact ⟨g,mg,(ag j).trans (atX j rfl),free⟩


/-- The omitted elements carry the empty induced structure and are
not incident to any tuple in this reduct. -/
theorem swap_free (L : Laws M) [DecidableEq M] {x y : M}
    (hx : ¬ Retained h x) (hy : ¬ Retained h y) : Preserves h (Equiv.swap x y) := by
  intro k s hs a
  have fix (v : Fin k → M) (r : RelMap s v) : Equiv.swap x y ∘ v = v := by
    funext i
    have hi := FiniteIso.retained_of_rel L s hs v r i
    exact Equiv.swap_apply_of_ne_of_ne (fun eq => hx (eq ▸ hi)) (fun eq => hy (eq ▸ hi))
  constructor
  · intro r
    have eq := fix _ r
    have back : Equiv.swap x y ∘ (Equiv.swap x y ∘ a) = a := by
      funext i
      exact (Equiv.swap x y).symm_apply_apply _
    rw [back] at eq
    exact eq.symm ▸ r
  · intro r
    rwa [fix _ r]

private theorem retained_succ {x : M} (k : Retained h x) : Retained (h+1) x := by
  rcases k with o | ⟨i,hi,n⟩ | ⟨i,hi,v⟩
  · exact .inl o
  · exact .inr (.inl ⟨i,Nat.lt_succ_of_lt hi,n⟩)
  · exact .inr (.inr ⟨i,Nat.lt_succ_of_lt hi,v⟩)

/-- A single step makes the designated element visible by the next
height. If it is in the order sort the next threshold bounds it. -/
theorem advance [Countable M] (L : Laws M) (pos : 0 < h) (x : M) :
    ∃ f : M ≃ M, Preserves h f ∧ Retained (h+1) (f x) ∧
      ¬ Below (L.order.value (h+1)) (f x) := by
  classical
  have lt := L.order.value_lt (Nat.lt_succ_self h)
  by_cases hi : Below (L.order.value h) x
  · obtain ⟨f,hf,eq,_⟩ := move L pos hi lt
    refine ⟨f,hf,?_⟩
    rw [eq]
    exact ⟨.inl (L.order.value_mem _),L.order.irrefl _⟩
  by_cases k : Retained h x
  · exact ⟨Equiv.refl _,fun _ _ _ => Iff.rfl,retained_succ k,
      fun t => hi (L.order.trans _ _ _ lt t)⟩
  obtain ⟨y,my⟩ := L.marks.nonempty h
  have ny := L.marks.typed _ _ my
  have no := L.order.disjoint (.nodes h) .order (by simp) y ny
  have free : ¬ Retained h y := by
    rintro (o|⟨j,hj,n⟩|⟨j,_,v⟩)
    · exact no o
    · exact L.order.disjoint (.nodes h) (.nodes j) (by simp; omega) y ny n
    · exact L.order.disjoint (.nodes h) (.vertices j) (by simp) y ny v
  refine ⟨Equiv.swap x y,swap_free L k free,?_⟩
  rw [Equiv.swap_apply_left]
  exact ⟨.inr (.inl ⟨h,Nat.lt_succ_self _,ny⟩),fun t => no (L.order.typed _ _ t).2⟩

end VCSimpler.FO.Auxiliary.Cofinal
