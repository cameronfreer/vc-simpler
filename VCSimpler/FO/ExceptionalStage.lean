module

public import VCSimpler.FO.ExceptionalThrough
public import VCSimpler.FO.ExceptionalOrderPatch

/-! # Automorphisms from anchored tuples in the exceptional models

Over a tuple containing the possible least upper bound and, in the
cofinal case, a near node at each near level, a complete type determines
an orbit. We use a finite reduct large enough to see the cut values
on both finite closures.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeEmbedding

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Restriction
open Exceptional LabelRead FiniteClosure

variable {M I : Type} [lang.Structure M] {a b : I → M}

private theorem unary {g : M ≃ M} {k : ℕ} (h : Through k g)
    (s : lang.Relations 1) (hs : s.val.1 ≤ k) (x : M) :
    RelMap s ![g x] ↔ RelMap s ![x] := by
  rw [← show g ∘ ![x] = ![g x] by funext i; fin_cases i; rfl]
  exact h s hs _

private theorem retain_seed [Finite I] (a : I → M) :
    ∃ h, ∀ k ≥ h, ∀ x ∈ seed a, Retained k x := by
  let _ := (seed_finite a).to_subtype
  choose r hr using fun x : seed a => (named_iff x.val).mp x.property.2
  obtain ⟨h,hb⟩ := (Set.finite_range r).bddAbove
  refine ⟨h,fun k le x hx => ?_⟩
  let z : seed a := ⟨x,hx⟩
  have l : r z ≤ h := hb (Set.mem_range_self _)
  rcases hr z with o | ⟨i,hi,v⟩ | ⟨i,hi,v⟩
  · exact .inl o
  · exact .inr (.inl ⟨i,by omega,v⟩)
  · exact .inr (.inr ⟨i,by omega,v⟩)

/-- The extra coordinates allow the reduct match to be continued at all levels. -/
theorem anchored_orbit [Countable M] [Finite I] (A : Laws M) (h : SameType a b)
    (near : A.order.Cofinal → ∀ i, NearLevel M i → ∃ j, Near i (a j))
    (fix : ∀ x, A.order.Upper x → (∀ y, A.order.Upper y → ¬ Below y x) →
      ∃ j, a j = x ∧ b j = x) :
    ∃ e : M ≃[lang] M, ∀ i, e (a i) = b i := by
  obtain ⟨l,ret⟩ := retain_seed a
  let D := carrier (l+1) (seed a)
  let E := carrier (l+1) (seed b)
  have fd : D.Finite := carrier_finite A.toLocalLaws _ (seed_finite a)
  have fe : E.Finite := carrier_finite A.toLocalLaws _ (seed_finite b)
  obtain ⟨n,bound⟩ := below_or_upper A.order (fd.union fe)
  obtain ⟨m,big,high⟩ := exists_level_above_cutValues A.order A.nodes A.marks
    (fd.union fe) (max n l)
  obtain ⟨g,hg,old⟩ := through_of_type A h (Nat.succ_pos m) (ret _ (by omega))
  have maps : ∀ x ∈ D, g x ∈ E := hg.carrier_mem A (by omega) h old
  have fixed (x) (u : A.order.Upper x) (least : ∀ y, A.order.Upper y → ¬ Below y x) :
      g x = x := by
    obtain ⟨i,ai,bi⟩ := fix x u least
    exact (congrArg g ai.symm).trans ((old i (fun w => w .order (ai.symm ▸ u.1))).trans bi)
  have compat (x : M) (hx : x ∈ D) (ox : InOrder x) :
      Below x (A.order.value (m+1)) ∨ A.order.Upper x ∧ A.order.Upper (g x) := by
    rcases bound (m+1) (by omega) x (.inl hx) ox with lo|u
    · exact .inl lo
    have mem : InOrder (g x) := (unary hg SortTag.order.symbol (Nat.zero_le _) _).mpr ox
    refine .inr ⟨u,?_⟩
    rcases bound (m+1) (by omega) (g x) (.inr (maps x hx)) mem with lo|up
    · obtain ⟨d,low⟩ := Through.patch hg.inverse A.order
      have eq := low ⟨_,mem⟩ lo
      rw [g.symm_apply_apply] at eq
      have w := (d.upper_iff ⟨_,mem⟩).mp (eq.symm ▸ u)
      exact (w.2 _ lo).elim
    exact up
  obtain ⟨e,low,agree⟩ := through_patch_upper hg D fd fixed compat
  let f : D → M := g ∘ Subtype.val
  have good : Match A A e l D f := by
    refine ⟨carrier_closed A.toLocalLaws _ _,hg.diagram_match (by omega) D,
      fun x hx => (agree ⟨_,hx⟩ x.property).symm,?_⟩
    intro x i hi nx
    by_cases r : Near i x.val
    · refine .inl ⟨r,?_⟩
      have nd : Node i (g x.val) := (unary hg (SortTag.nodes i).symbol
        (by have : i < m+1 := by omega
            cases i <;> exact this) _).mpr nx
      by_contra bad
      obtain ⟨t,v⟩ := (existsUnique_cutValue A.order A.nodes A.marks A.childSupply nd bad).exists
      have lt := (high m le_rfl (g x.val) (.inr (maps _ x.property)) i t v).2
      have w := Through.cut hg.inverse A (by omega) v lt
      rw [g.symm_apply_apply] at w
      exact w.not_near A.nodes A.marks r
    obtain ⟨t,v⟩ := (existsUnique_cutValue A.order A.nodes A.marks A.childSupply nx r).exists
    have lt := (high m le_rfl x (.inl x.property) i t v).2
    let u : OrderPoint M := ⟨t,v.inOrder⟩
    refine .inr ⟨u,v,?_⟩
    rw [low u lt]
    exact hg.cut A (by omega) v lt
  have mem (j) (hj : a j ∉ unused M) : a j ∈ D :=
    subset_carrier _ _ ⟨Set.mem_range_self j,hj⟩
  have anch (co : A.order.Cofinal) (i) (ni : NearLevel M i) : ∃ x : D, Near i x.val := by
    obtain ⟨j,hj⟩ := near co i ni
    exact ⟨⟨a j,mem j (fun u => u (.nodes i) hj.node)⟩,hj⟩
  let p : Stage A A e := ⟨l,D,f,fd,carrier_retained A.toLocalLaws (ret _ (by omega)),good,anch⟩
  obtain ⟨u,hu⟩ := LabelRead.Match.extendUnused h.unused_iff h.eq_iff
  obtain ⟨v,vh,vu⟩ := (Stage.moves e (fun _ => Iff.rfl)).extend A A p u
  refine ⟨v,fun j => ?_⟩
  by_cases hj : a j ∈ unused M
  · exact (vu ⟨_,hj⟩).trans (hu j hj)
  exact vh _ _ ⟨mem j hj,old j hj⟩

end VCSimpler.FO.Auxiliary.PrimeEmbedding
