module

public import VCSimpler.ProcessCount

/-! # Top points and attainment of the process rank -/

@[expose] public section

namespace VCSimpler.Scott

open TauCeti Ordinal Reading UncountableModel FirstOrder.Language Chart Coding

universe u

variable {M : Type u} [chartLanguage.Structure M] {l : M → Stamp}

/-- A surviving singleton has copies that depart arbitrarily late. Its
orbit therefore cannot stabilize at any countable depth. -/
theorem survivor_rank (rec : Receiver first l) {x : M} (top : l x = none) :
    Ordinal.lift.{u} first ≤ orbitRank (L := chartLanguage) (fun _ : Fin 1 => x) := by
  by_contra! early
  obtain ⟨α,lt,eq⟩ := Ordinal.lt_lift_iff.mp early
  obtain ⟨C,src⟩ := singleton_occurs rec.1 x
  let E := C.project α lt.le
  have law := Tables.lawful_const E.legal (finalTop E.label) (le_refl (E.topGrade : ℕ∞))
  let D := (E.appendBlock law).promote ((Cardinal.isSuccLimit_omega 1).succ_lt lt).le
  have empty : finalTop D.label = ∅ := by
    change finalTop (E.appendBlock law).label = _
    rw [E.append_survivors]
    ext i
    simp [Tables.mem_threshold]
  have fixed := (fixed_empty_iff D (emptyMap 1)).mpr (D.tables.grade_eq_zero_iff.mpr empty)
  have root : Occurs l (Generic.uniform first 0) Fin.elim0 :=
    ⟨names_empty rec.1,fun i => Fin.elim0 i⟩
  obtain ⟨ys,dst,_⟩ := rec.copy (Generic.empty_embeds D (emptyMap 1)) fixed root
  let v := receiver_project rec lt.le
  have s : Occurs (fun a => (l a).project α) E (fun _ : Fin 1 => x) :=
    ⟨src.1,fun i => congrArg (Stamp.project α) (src.2 i)⟩
  have d : Occurs (fun a => (l a).project α) E ys := by
    refine ⟨dst.1,fun i => ?_⟩
    change (l (ys i)).project α = _
    rw [dst.2]
    exact E.append_project (fun _ => (E.topGrade : ℕ∞)) i
  have small := (depth_iff v v s).mpr d
  have stable := orbitRank_mem_orbitStable (L := chartLanguage) (fun _ : Fin 1 => x)
  rw [← eq,mem_orbitStable_iff] at stable
  have big := stable ys ((BFEquiv.lift α _ _).mpr small) (Ordinal.lift.{u} first)
  have same := stamps_of_depth first rec rec ((BFEquiv.lift first _ _).mp big) 0
  have hm : 0 ∈ finalTop D.label := mem_finalTop.mpr ((dst.2 0).symm.trans (same.symm.trans top))
  simp [empty] at hm

theorem empty_determines (free : ∀ x, l x ≠ none) : Determines l ∅ first := by
  intro n D xs occ _
  have empty : finalTop D.label = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact free _ ((occ.2 i).trans (mem_finalTop.mp hi))
  rw [empty]
  exact fun W hw _ => Finset.subset_empty.mp (Tables.subset_of_thin D.legal hw)

/-- When no point survives, choose a cover and a single countable depth
at which every stamp in that cover is already visible. -/
theorem rank_below_of_no_top (rec : Receiver first l) (free : ∀ x, l x ≠ none)
    {n} (a : Fin n → M) :
    orbitRank (L := chartLanguage) a < Ordinal.lift.{u} first := by
  obtain ⟨m,C,xs,f,diag,eq⟩ := common_cover rec.1 a
  obtain ⟨α,visible⟩ := Stamp.finite_visible (Cardinal.isSuccLimit_omega 1) (l ∘ xs)
    (fun _ => rec.1.visible _)
  have ex := exact_above_determining rec (empty_determines free)
  have stable := (process_le (M := M) first).mpr (stable_generic rec ex)
  have high := (selfStabilizationOrdinal_le_iff (L := chartLanguage) M).mp stable
  have small : α.val + ω < first := isPrincipal_add_omega 1 α.property omega0_lt_omega_one
  refine lt_of_le_of_lt (orbitRank_le a ?_) (Ordinal.lift_lt.mpr small)
  rw [mem_orbitStable_iff]
  intro b h β
  obtain ⟨ys,bf,hy⟩ := extend_at_limit ((BFEquiv.lift _ _ _).mp h) xs f eq
  have v := receiver_project rec α.property.le
  have named := names_self diag
  have other := (BFEquiv.zero.mp (bf.mono bot_le)).rel_iff C id |>.mp named
  have matching : Match l l a b := by
    refine ⟨_,C,xs,ys,f,named,other,fun i => ?_,eq,hy⟩
    have same : (l (xs i)).project α = (l (ys i)).project α := stamps_of_depth _ v v bf i
    have full : (l (ys i)).project α = l (xs i) := same.symm.trans (visible i)
    rcases he : l (xs i) with _ | w
    · exact (free _ he).elim
    · exact (Stamp.eq_of_project_some (full.trans he)).symm
  exact high.bfEquiv_of_bfEquiv ((BFEquiv.lift first _ _).mpr (matching.depth first rec rec))

theorem internal_iff_no_top (rec : Receiver first l)
    (r : processRank M = Ordinal.lift.{u} first) :
    internalRank M = Ordinal.lift.{u} first ↔ ∀ x, l x ≠ none := by
  constructor
  · intro eq x h
    exact (survivor_rank rec h).not_gt ((orbitRank_lt_internalScottRank
      (L := chartLanguage) (fun _ : Fin 1 => x)).trans_eq eq)
  · intro free
    exact le_antisymm ((internalScottRank_le_iff _ _).mpr (fun _ => rank_below_of_no_top rec free))
      (r.symm.trans_le selfStabilizationOrdinal_le_internalScottRank)

end VCSimpler.Scott
