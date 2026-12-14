module

public import VCSimpler.FO.AuxiliaryExceptionIso

/-! # Finite tuples of the prime candidate

On a fixed finite set a sufficiently tall reduct already determines the
automorphism orbit. We patch the action on the order above the last
retained threshold, and read all finite cuts below that threshold.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeEmbedding

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction Exceptional

variable {M N : Type} [lang.Structure M] [lang.Structure N] {k : ℕ}

/-- Agreement on the relational reduct up to and including height k. -/
def Through (k : ℕ) (g : M ≃ N) : Prop :=
  ∀ {r} (s : lang.Relations r), s.val.1 ≤ k →
    ∀ a : Fin r → M, RelMap s (g ∘ a) ↔ RelMap s a

namespace Through

variable {g : M ≃ M} (h : Through k g)

include h

private theorem one (s : lang.Relations 1) (hs : s.val.1 ≤ k) (x : M) :
    RelMap s ![g x] ↔ RelMap s ![x] := by
  rw [← show g ∘ ![x] = ![g x] by funext i; fin_cases i; rfl]
  exact h s hs _

private theorem two (s : lang.Relations 2) (hs : s.val.1 ≤ k) (x y : M) :
    RelMap s ![g x,g y] ↔ RelMap s ![x,y] := by
  rw [← show g ∘ ![x,y] = ![g x,g y] by funext i; fin_cases i <;> rfl]
  exact h s hs _

private theorem fixes (o : OrderLaws M) (i : ℕ) (hi : i ≤ k) :
    g (o.value i) = o.value i := by
  apply (o.threshold_iff i _).mp
  exact (h.one (thresholdSymbol i) (by
    match i with
    | 0 | 1 | _+2 => exact hi) _).mpr (o.threshold_value i)

/-- Keep the order permutation below the last named constant and
use the identity everywhere else. This now fixes *all* constants. -/
theorem patch (o : OrderLaws M) :
    ∃ e : ThresholdIso o o, ∀ x : OrderPoint M,
      Below x.val (o.value k) → (e.toEquiv x).val = g x.val := by
  classical
  let := o.asLinearOrder
  have mem (x : M) : InOrder (g x) ↔ InOrder x :=
    h.one SortTag.order.symbol (Nat.zero_le _) _
  let f : OrderPoint M → OrderPoint M := fun x => ⟨g x.val,(mem _).mpr x.property⟩
  have mono : StrictMono f := fun x y lt => (h.two ltSymbol (Nat.zero_le _) x y).mpr lt
  have fix (i) (hi : i ≤ k) : f (o.point i) = o.point i := Subtype.ext (h.fixes o i hi)
  have low (x) : f x < o.point k ↔ x < o.point k := by
    simpa only [fix k le_rfl] using mono.lt_iff_lt (a := x) (b := o.point k)
  let u := fun x => if x < o.point k then f x else x
  have inc : StrictMono u := by
    intro x y lt
    by_cases hy : y < o.point k
    · simpa only [u,ite_eq_left hy,ite_eq_left (lt.trans hy)] using mono lt
    rw [show u y = y from ite_eq_right hy]
    by_cases hx : x < o.point k
    · rw [show u x = f x from ite_eq_left hx]
      exact lt_of_lt_of_le ((low x).mpr hx) (le_of_not_gt hy)
    rw [show u x = x from ite_eq_right hx]
    exact lt
  have onto : Function.Surjective u := by
    intro y
    by_cases hy : y < o.point k
    · obtain ⟨a,ha⟩ := g.surjective y.val
      let x : OrderPoint M := ⟨a,(mem _).mp (ha.symm ▸ y.property)⟩
      have eq : f x = y := Subtype.ext ha
      have hx := (low x).mp (eq.symm ▸ hy)
      exact ⟨x,(ite_eq_left hx).trans eq⟩
    exact ⟨y,ite_eq_right hy⟩
  have allfix (i) : u (o.point i) = o.point i := by
    unfold u
    split
    · next lt => exact fix i ((o.value_lt_iff i k).mp lt).le
    · rfl
  refine ⟨⟨Equiv.ofBijective u ⟨inc.injective,onto⟩,fun _ _ => inc.lt_iff_lt,allfix⟩,?_⟩
  intro x hx
  exact congrArg Subtype.val (show u x = f x from ite_eq_left hx)

private theorem ancestor {i j : ℕ} {x y : M} (a : Ancestor i x j y) (hj : j < k) :
    Ancestor i (g x) j (g y) := by
  induction a with
  | refl hx =>
    exact .refl ((h.one (SortTag.nodes i).symbol (by cases i <;> exact hj) _).mpr hx)
  | step a p ih =>
    exact (ih (Nat.lt_of_succ_lt hj)).step ((h.two (parentSymbol _) hj _ _).mpr p)

/-- The cut value is visible as a similarity to a projected mark in
the reduct, provided its value lies below the last threshold. -/
theorem cut (A : Laws M) {i : ℕ} {x t : M} (hi : i < k)
    (v : HasCutValue A.order i x t) (lt : Below t (A.order.value k)) :
    HasCutValue A.order i (g x) (g t) := by
  obtain _ | m := k
  · omega
  obtain ⟨z,p,s⟩ := v.representative A.nodes A.marks (Nat.le_of_lt_succ hi)
  obtain ⟨y,my,a⟩ := p
  refine ⟨m,g z,⟨g y,?_,h.ancestor a (Nat.lt_succ_self m)⟩,?_,?_⟩
  · exact (h.one (markSymbol m) (by cases m <;> exact le_rfl) _).mpr my
  · unfold Similarity
    rw [← show g ∘ ![x,z,t] = ![g x,g z,g t] by funext j; fin_cases j <;> rfl]
    exact (h (similaritySymbol i) (by cases i <;> exact hi) _).mpr s
  · rw [← h.fixes A.order (m+1) le_rfl]
    exact (h.two ltSymbol (Nat.zero_le _) _ _).mpr lt

end Through

/-- Every automorphism of this reduct agrees on S with a full automorphism. -/
def Determines (S : Set M) (k : ℕ) : Prop :=
  ∀ g : M ≃ M, Through k g → ∃ a : M ≃[lang] M, ∀ x ∈ S, a x = g x

/-- A finite tuple has its orbit determined by some finite reduct.
Only the source model needs the three prime-model hypotheses. -/
theorem finite_orbit [Countable M] (A : Laws M) (co : A.order.Cofinal)
    (named : ∀ x : M, ∃ s, InSort s x) (miss : ∀ i, ¬ NearLevel M i)
    {S : Set M} (fin : S.Finite) (b : ℕ) : ∃ k > b, Determines S k := by
  have ht (x : M) : ∃ i, Retained i x := by
    obtain ⟨s,hs⟩ := named x
    exact (named_iff x).mp (fun u => u s hs)
  choose r hr using ht
  obtain ⟨h,hb⟩ := (fin.image r).bddAbove
  have seed (x) (hx : x ∈ S) : Retained (h+1) x := by
    have le : r x ≤ h := hb (Set.mem_image_of_mem r hx)
    rcases hr x with o | ⟨i,hi,v⟩ | ⟨i,hi,v⟩
    · exact .inl o
    · exact .inr (.inl ⟨i,by omega,v⟩)
    · exact .inr (.inr ⟨i,by omega,v⟩)
  obtain ⟨D,_,fd,sub,keep,cl,_⟩ := A.toLocalLaws.finite_marked_closure
    (Nat.succ_pos _) fin seed
  have bound (x : M) : ∃ i, InOrder x → Below x (A.order.value i) := by
    by_cases hx : InOrder x
    · by_contra bad
      exact A.order.cofinal_iff_no_upper_bound.mp co
        ⟨x,hx,fun i hi => bad ⟨i,fun _ => hi⟩⟩
    exact ⟨0,fun v => (hx v).elim⟩
  choose j hj using bound
  obtain ⟨n,hn⟩ := (fd.image j).bddAbove
  obtain ⟨m,big,high⟩ := exists_level_above_cutValues A.order A.nodes A.marks fd (max b (max h n))
  have low (x : D) (hx : InOrder x.val) : Below x.val (A.order.value (m+1)) := by
    have : j x.val ≤ n := hn (Set.mem_image_of_mem j x.property)
    exact A.order.trans _ _ _ (hj x hx) (A.order.value_lt (by omega))
  refine ⟨m+1,by omega,?_⟩
  intro g hg
  obtain ⟨e,he⟩ := hg.patch A.order
  let f : D → M := fun x => g x.val
  have good : Match A A e h D f := by
    refine ⟨cl,⟨g.injective.comp Subtype.val_injective,?_⟩,?_,?_⟩
    · intro s t
      have le := ((mem_unmarkedSymbols (h+1) s.val).mp s.property).1
      exact hg s.val.2 (le.trans (by omega)) (Subtype.val ∘ t)
    · intro x hx
      exact (he ⟨_,hx⟩ (low x hx)).symm
    · intro x i hi nx
      obtain ⟨t,v⟩ := (existsUnique_cutValue A.order A.nodes A.marks A.childSupply nx
        (fun near => miss i ⟨_,near⟩)).exists
      have lt := (high m le_rfl x x.property i t v).2
      let u : OrderPoint M := ⟨t,v.inOrder⟩
      refine .inr ⟨u,v,?_⟩
      rw [he u lt]
      exact hg.cut A (by omega) v lt
  let p : Stage A A e := ⟨h,D,f,fd,keep,good,fun _ i near => (miss i near).elim⟩
  obtain ⟨a,ha⟩ := p.extend (fun _ => Iff.rfl) rfl
  exact ⟨a,fun x hx => ha x _ ⟨sub hx,rfl⟩⟩

end VCSimpler.FO.Auxiliary.PrimeEmbedding
