module

public import VCSimpler.FO.InitialCutGame
public import VCSimpler.FO.AuxiliaryCutFinish

/-! # The initial move over matched stable cuts

Advance the matched ends beyond a finite request, then use S5 under
the matched near node. The new end need not stabilize: agreement at ω
only uses the resulting finite match and its cut values.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.CutLift.Concrete.Cut

open FirstOrder FirstOrder.Language Finset Survival FiniteClosure Exceptional
open TauCeti Ordinal
open scoped Classical

variable {M N : Type} [lang.Structure M] [lang.Structure N]
  [DecidableEq M] [DecidableEq N]
  {A : Laws M} {B : Laws N} {p : ℕ → M} {q : ℕ → N}
  [DecidableEq (Point A p)] [DecidableEq (Point B q)]
  {c : A.order.Cofinal} {d : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {e : ThresholdIso A.order B.order}
  (C : Cut A B c d hp hq e)

/-- The entire initial request has a single response preserving the fixed
order and the cut values of every node in the generated diagram. -/
theorem initial_extend {D : Set M} (fin : D.Finite) {k : ℕ} (keep : ∀ x ∈ D, Retained k x) :
    ∃ i ≥ k, ∃ (Q : Set M) (g : Q → N), Q.Finite ∧ (∀ x ∈ Q, Retained (i+1) x) ∧
      Exceptional.Match A B e i Q g ∧ D ⊆ Q ∧
      ∀ x : C.dom, ∃ hx : x.val ∈ Q, g ⟨x.val,hx⟩ = C.map x := by
  obtain ⟨i,hi,⟨z⟩⟩ := continuation_exists A B c d hp hq e C C.block le_rfl C.r C.t
    C.hr C.ht (max C.height k)
  let F := univ.image C.r
  let P := continuation C.dom p F i
  let S := insert (p i) (C.dom ∪ (supportAt F i : Set M))
  have fp : P.Finite := carrier_finite A.toLocalLaws _
    ((C.left.fin.union (supportAt F i).finite_toSet).insert _)
  have cp : ClosedThrough (i+1) P := carrier_closed A.toLocalLaws _ _
  have sp : S ⊆ P := subset_carrier _ _
  have kp : ∀ x ∈ P, Retained (i+1) x := by
    apply carrier_retained A.toLocalLaws
    rintro x (rfl|hx|hx)
    · exact .inr (.inl ⟨i,Nat.lt_succ_self _,(hp.near A.marks i).node⟩)
    · exact InitialCut.retained_mono (by omega) (C.left.keep _ hx)
    · exact .inr (.inr ⟨i,Nat.lt_succ_self _,supportAt_vertex A _ _ hx⟩)
  let Q := carrier (i+1) (P ∪ D)
  have fq : Q.Finite := carrier_finite A.toLocalLaws _ (fp.union fin)
  have cq : ClosedThrough (i+1) Q := carrier_closed A.toLocalLaws _ _
  have pq : P ⊆ Q := fun _ hx => subset_carrier _ _ (.inl hx)
  have dq : D ⊆ Q := fun _ hx => subset_carrier _ _ (.inr hx)
  have kq : ∀ x ∈ Q, Retained (i+1) x := by
    apply carrier_retained A.toLocalLaws
    rintro x (hx|hx)
    · exact kp _ hx
    · exact InitialCut.retained_mono (by omega) (keep _ hx)
  let top : P := ⟨p i,sp (.inl rfl)⟩
  have near : Near i (z.f top) := (z.path top rfl).symm ▸ hq.near B.marks i
  obtain ⟨g,mg,old,og,_,ag⟩ := B.extend_below_near A e (Nat.succ_pos i) fq pq cp cq kq
    z.matched z.orders top (hp.near A.marks i) near
  refine ⟨i,by omega,Q,g,fq,kq,⟨cq,mg,og,fun a j hj => ag a j (Nat.lt_succ_of_le hj)⟩,
    dq,fun x => ?_⟩
  have hx : x.val ∈ P := sp (.inr (.inl x.property))
  exact ⟨pq hx,(old ⟨_,hx⟩).trans (z.old _ x.property)⟩

variable {n : ℕ} {a : Fin n → M} {b : Fin n → N}
  (u : ↥(unused M) ≃ ↥(unused N))

/-- One reply works at all finite depths in the full auxiliary language. -/
theorem initial_forth (h : ∀ i, C.view.full u (a i) (b i)) (x : M) :
    ∃ y, BFEquiv (L := lang) (ω : Ordinal.{0}) (n+1) (Fin.snoc a x) (Fin.snoc b y) := by
  by_cases ux : x ∈ unused M
  · refine ⟨(u ⟨x,ux⟩).val,C.matched.bf_omega C.left.fin C.left.keep u ?_⟩
    intro i
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact .inr ⟨⟨x,ux⟩,rfl,rfl⟩
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact h j
  obtain ⟨k,hk⟩ := (named_iff x).mp ux
  obtain ⟨_,_,Q,g,fin,keep,matchQ,sub,old⟩ :=
    C.initial_extend (Set.finite_singleton x) (k := k) (by rintro _ rfl; exact hk)
  have hx : x ∈ Q := sub (Set.mem_singleton _)
  refine ⟨g ⟨x,hx⟩,matchQ.bf_omega fin keep u ?_⟩
  intro i
  cases i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact .inl ⟨hx,trivial⟩
  | cast j =>
    simp only [Fin.snoc_castSucc]
    rcases h j with named|free
    · obtain ⟨hj,eq⟩ := (C.view_rel _ _).mp named
      obtain ⟨mem,hit⟩ := old ⟨_,hj⟩
      exact .inl ⟨mem,hit.trans eq⟩
    · exact .inr free

/-- Initial move lemma for arbitrary tuples in a stable cut, including
any unused elements paired by the specified bijection. -/
theorem initial_bf (h : ∀ i, C.view.full u (a i) (b i)) :
    BFEquiv (L := lang) (ω + 1 : Ordinal.{0}) n a b := by
  rw [BFEquiv.add_one]
  refine ⟨C.matched.bf_omega C.left.fin C.left.keep u h,C.initial_forth u h,?_⟩
  obtain ⟨D,rev⟩ := C.reverse
  have back (i) : D.view.full u.symm (b i) (a i) := by
    rw [rev]
    rcases h i with named | ⟨z,hz,eq⟩
    · exact .inl named
    · exact .inr ⟨u z,eq,(congrArg Subtype.val (u.symm_apply_apply z)).trans hz⟩
  intro y
  obtain ⟨x,hx⟩ := D.initial_forth u.symm back y
  exact ⟨x,hx.symm⟩

end VCSimpler.FO.Auxiliary.CutLift.Concrete.Cut
