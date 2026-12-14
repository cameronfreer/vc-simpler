module

public import VCSimpler.FO.AuxiliaryPrimeEffectiveOrbits

/-! # Finite cut certificates for prime orbits

The small diagram contains the tuple closed through h + 1. The larger
diagram includes a marked path through m. Its top threshold bounds the
order points of the small diagram and the similarities to this path.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.OrbitCertificates

open FirstOrder FirstOrder.Language Restriction Exceptional PrimeEmbedding PrimeModel

variable {M : Type} [lang.Structure M] {h m : ℕ} {D E : Set M} {z : ℕ → M}

/-- All the comparisons in the certificate are internal to E. -/
structure Window (h m : ℕ) (D E : Set M) (z : ℕ → M) (t : M) : Prop where
  le : h ≤ m
  sub : D ⊆ E
  small : ClosedThrough (h+1) D
  large : ClosedThrough (m+1) E
  keep : ∀ x ∈ D, Retained (h+1) x
  retained : ∀ x ∈ E, Retained (m+1) x
  marks : MarkedThrough m z
  path : ∀ i ≤ m, z i ∈ E
  top : Threshold (m+1) t
  low : ∀ x ∈ D, InOrder x → Below x t
  cut : ∀ x ∈ D, ∀ i ≤ h, Node i x → ∃ d ∈ E, Similarity i x (z i) d ∧ Below d t

/-- Cofinality puts finitely many order points below the top. Absence
of near nodes makes all the required similarities strictly lower too. -/
theorem exists_window (c : Candidate M) {S : Set M} (fin : S.Finite) :
    ∃ h m D E z t, E.Finite ∧ S ⊆ D ∧ Window h m D E z t := by
  obtain ⟨A,co,named,miss⟩ := c
  have ht (x : M) : ∃ i, Retained i x := by
    obtain ⟨s,hs⟩ := named x
    exact (named_iff x).mp (fun u => u s hs)
  choose r hr using ht
  obtain ⟨h,hb⟩ := (fin.image r).bddAbove
  have mono {x : M} {i j : ℕ} (hx : Retained i x) (le : i ≤ j) : Retained j x := by
    rcases hx with o | ⟨k,hk,v⟩ | ⟨k,hk,v⟩
    · exact .inl o
    · exact .inr (.inl ⟨k,hk.trans_le le,v⟩)
    · exact .inr (.inr ⟨k,hk.trans_le le,v⟩)
  have seed (x) (hx : x ∈ S) : Retained (h+1) x :=
    mono (hr x) (Nat.le_succ_of_le (hb (Set.mem_image_of_mem r hx)))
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
  obtain ⟨m,big,high⟩ := exists_level_above_cutValues A.order A.nodes A.marks fd (max h n)
  obtain ⟨E,z,fe,inc,ret,closed,path,mem⟩ := A.toLocalLaws.finite_marked_closure
    (Nat.succ_pos m) fd (fun x hx => mono (keep x hx) (by omega))
  refine ⟨h,m,D,E,z,_,fe,sub,by omega,inc,cl,closed,keep,ret,path,
    fun i hi => mem i (Nat.lt_succ_of_le hi),A.order.threshold_value _,?_,?_⟩
  · intro x hx ox
    have : j x ≤ n := hn (Set.mem_image_of_mem j hx)
    exact A.order.trans _ _ _ (hj x ox) (A.order.value_lt (by omega))
  · intro x hx i hi nx
    obtain ⟨d,v⟩ := (existsUnique_cutValue A.order A.nodes A.marks A.childSupply nx
      (fun near => miss i ⟨_,near⟩)).exists
    have lt := (high m le_rfl x hx i d v).2
    have zi : Projected i m (z i) :=
      ⟨z m,path.marked m le_rfl,path.ancestor A.marks (by omega) le_rfl⟩
    have s := v.similarity A.nodes A.marks zi lt
    exact ⟨d,closed.similarity i (by omega) x (inc hx) _ (mem i (by omega)) _ s,s,lt⟩

variable [Countable M] {t : M}

/-- Soundness does not require cofinality or the absence of near nodes
in the small diagram as additional hypotheses. -/
theorem Window.determines (w : Window h m D E z t) (A : Laws M)
    (miss : ∀ i, ¬ NearLevel M i) (fin : E.Finite) : Determines D (m+1) := by
  have le := w.le
  have top := (A.order.threshold_iff _ _).mp w.top
  intro g hg
  obtain ⟨e,he⟩ := hg.patch A.order
  let f : D → M := fun x => g x.val
  have good : Match A A e h D f := by
    refine ⟨w.small,⟨g.injective.comp Subtype.val_injective,?_⟩,?_,?_⟩
    · intro s a
      have hs := ((mem_unmarkedSymbols (h+1) s.val).mp s.property).1
      exact hg s.val.2 (hs.trans (by omega)) (Subtype.val ∘ a)
    · intro x hx
      exact (he ⟨_,hx⟩ (top ▸ w.low x x.property hx)).symm
    · intro x i hi nx
      obtain ⟨d,_,s,lt⟩ := w.cut x x.property i (by omega) nx
      rw [top] at lt
      have v : HasCutValue A.order i x.val d :=
        ⟨m,z i,⟨z m,w.marks.marked m le_rfl,w.marks.ancestor A.marks (by omega) le_rfl⟩,s,lt⟩
      let u : OrderPoint M := ⟨d,v.inOrder⟩
      refine .inr ⟨u,v,?_⟩
      rw [he u lt]
      exact hg.cut A (by omega) v lt
  let p : Stage A A e :=
    ⟨h,D,f,fin.subset w.sub,w.keep,good,fun _ i near => (miss i near).elim⟩
  obtain ⟨a,ha⟩ := p.extend (fun _ => Iff.rfl) rfl
  exact ⟨a,fun x hx => ha x _ ⟨hx,rfl⟩⟩

/-- Agreement on the large unmarked table and positive path literals
suffices to move all the small coordinates at once. -/
theorem Window.orbit (w : Window h m D E z t) (c : Candidate M) (fin : E.Finite)
    {ι : Type} [Finite ι] {a b : ι → M} (ia : Function.Injective a) (ra : Set.range a = E)
    (same : (diagram (m+1) a).Matches b)
    (marks : ∀ i ≤ m, ∃ j, Marked i (a j) ∧ Marked i (b j)) :
    ∃ σ : M ≃[lang] M, ∀ j, a j ∈ D → σ (a j) = b j := by
  obtain ⟨L,_,_,miss⟩ := c
  have eq := eq_diagram rfl same
  have cl : ClosedThrough (m+1) (Set.range a) := ra.symm ▸ w.large
  have keep (j) := w.retained (a j) (ra ▸ Set.mem_range_self j)
  let p : FiniteIso.Match (m+1) M M := {
    ι := ι
    fin := inferInstance
    a := a
    b := b
    ia := ia
    ib := same.1
    ca := cl
    cb := (finiteLaws_iff L same.1 _).mp (by rw [← eq]; exact (finiteLaws_iff L ia _).mpr cl)
    ka := keep
    kb := fun j => by
      rw [← retained_iff _ b j,← eq]
      exact (retained_iff _ a _).mpr (keep j)
    same := eq
    marks := fun i hi => marks i (Nat.le_of_lt_succ hi) }
  obtain ⟨g,hg,old,_⟩ := p.extend L L (Nat.succ_pos _) (Equiv.refl _)
  obtain ⟨σ,hσ⟩ := w.determines L miss fin g hg
  exact ⟨σ,fun j hj => (hσ _ hj).trans (old j)⟩

end VCSimpler.FO.Auxiliary.OrbitCertificates
