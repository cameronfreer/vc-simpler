module

public import VCSimpler.RequestChain
public import VCSimpler.OnePoint

/-! # Recovering successor offsets by a single pair test -/

@[expose] public section

namespace VCSimpler.Reading

open Chart Coding

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

theorem singleton_occurs (law : Lawful ξ l) (x : M) :
    ∃ C : Chart (Fin 1) ξ, Occurs l C (fun _ => x) := by
  obtain ⟨n,a,ys,f,diag,eq⟩ := common_cover law (fun _ : Fin 1 => x)
  let e : Fin 1 ↪ Fin n := ⟨f,Function.injective_of_subsingleton _⟩
  let D := law.namedChart a ys (names_self diag)
  have cl : D.tables.closed (carrier e) := by
    rw [show carrier e = {f 0} by ext i; simp [carrier,e]]
    exact D.tables.singleton_closed _
  exact ⟨D.restrict e cl,eq ▸ ((diag.2 _ _ f).mpr (D.restrict_embeds e cl).fits),
    fun i => congrArg l (congrFun eq i).symm⟩

theorem row_le_offset {X : Type} [DecidableEq X] [Fintype X] {p : Tables X}
    {B : Finset X} {r : X → ℕ∞} (hr : p.Lawful B r) {i} (hi : i ∈ B) : ↑(p.row B i) ≤ r i := by
  rcases hr.cap with h | h
  · exact (h i hi).ge.trans (min_le_left ..)
  · exact (ENat.natCast_le_natCast.mpr (p.row_le_grade hi)).trans ((h i hi).ge.trans (min_le_left ..))

/-- The row at the first coordinate is the only numerical datum needed by the test. -/
def Probe (l : M → Stamp) (x : M) (n : ℕ) :=
  ∃ (y : M) (P : BaseChart 2), l y = none ∧ Names P ![x,y] ∧ n ≤ P.val.row Finset.univ 0

theorem probe_pair {C : Chart (Fin 1) (Order.succ ξ)} (present : (C.label 0).Present ξ)
    (d : ℕ+) (large : C.atGrade ξ ≤ d.val) (le : ↑d.val ≤ (C.label 0).offset ξ) :
    ∃ P : Chart (Fin 2) (Order.succ ξ), C.Embeds P (Fin.castAddEmb 1) ∧ P.Fixed (Fin.castAddEmb 1) ∧
      P.label 1 = some (ξ,d) ∧ d.val = P.tables.row Finset.univ 0 := by
  let D := Uniform.departing (Fin 1) d (Order.lt_succ ξ)
  let p := indexedPlacement (Fin.castAddEmb (n := 0) 1) 1 rfl rfl False
  have hc := Generic.empty_embeds C (Fin.castAddEmb (n := 0) 1)
  have hd := Generic.empty_embeds D (Fin.castAddEmb (n := 0) 1)
  let J := p.join hc hd
  let u := p.input hc hd
  let P := u.amalgam
  have hl : C.Embeds P p.left := Placement.embeds_of_exact _ _ _ u.exact_left
  have hr : D.Embeds P p.right := Placement.embeds_of_exact _ _ _ u.exact_right
  have h₀ : P.label 0 = C.label 0 := (hl.label 0).symm
  have h₁ : P.label 1 = some (ξ,d) := (hr.label 0).symm
  refine ⟨P,hl,?_,h₁,?_⟩
  · have sub : finalTop P.label ⊆ carrier (Fin.castAddEmb (n := 1) 1) := by
      intro i hi
      fin_cases i
      · exact Finset.mem_map_of_mem p.left (Finset.mem_univ 0)
      · cases h₁.symm.trans (mem_finalTop.mp hi)
    intro W h eq
    rwa [Finset.inter_eq_left.mpr ((Tables.subset_of_thin P.legal h).trans sub),
      Finset.inter_eq_left.mpr sub] at eq
  have present' (i : Fin 2) : (P.label i).Present ξ := by
    fin_cases i
    · change (P.label 0).Present ξ; rwa [h₀]
    · change (P.label 1).Present ξ; rw [h₁]; exact le_rfl
  have start : startingMask P.label ξ = Finset.univ :=
    Finset.eq_univ_of_forall (fun i => mem_startingMask.mpr (present' i))
  have grade : J.height Finset.univ = d.val := by
    have hg : P.atGrade ξ = max (C.atGrade ξ) (D.atGrade ξ) := p.grade_start hc hd ξ
    have hD : D.atGrade ξ = d.val := Uniform.grade d ⟨0,mem_startingMask.mpr le_rfl⟩
    rw [hD,max_eq_right large] at hg
    unfold atGrade at hg
    rw [start] at hg
    exact (J.tables_grade u.labelData.protection _ _).symm.trans hg
  have inactive : ¬ u.labelData.Active Finset.univ := by
    rintro ⟨β,hβ,_,i,_,low⟩
    change (P.label i).offset β < ↑(J.height Finset.univ) at low
    rw [grade] at low
    rcases (Order.lt_succ_iff.mp hβ).eq_or_lt with rfl|lt
    · fin_cases i
      · exact low.not_ge (h₀ ▸ le)
      · exact low.not_ge (show ↑d.val ≤ (P.label 1).offset _ by simp [h₁,Stamp.offset])
    · rw [(Stamp.present_of_lt lt (present' i)).2] at low
      exact not_top_lt low
  have empty : J.overlap = ∅ := p.meet.trans (by simp [carrier])
  have nm (F : Piece (Fin 2)) (h : F.points.Nonempty) : ¬ F.minimal Finset.univ J.overlap := by
    intro m
    have bad := m _ (Tables.empty_thin F.legal _) (by ext; simp [empty])
    obtain ⟨i,hi⟩ := h
    exact Finset.notMem_empty (⟨i,hi⟩ : F.points) (bad.symm ▸ F.mem_cut.mpr (Finset.mem_univ _))
  have uniform := u.labelData.uniform_inactive inactive
    (nm _ ⟨_,Finset.mem_map_of_mem p.left (Finset.mem_univ 0)⟩)
    (nm _ ⟨_,Finset.mem_map_of_mem p.right (Finset.mem_univ 0)⟩)
  apply ENat.natCast_inj.mp
  exact (congrArg Nat.cast grade.symm).trans ((uniform _ (Finset.mem_univ 0)).symm.trans
    (u.labelData.installed.toRows.entry_on (Finset.mem_univ 0)).symm)

theorem probe_iff (u : Receiver (Order.succ ξ) l) {x : M} (hx : (l x).Present ξ) (n : ℕ) :
    Probe (fun z => (l z).project ξ) x n ↔ (n : ℕ∞) ≤ (l x).offset ξ := by
  constructor
  · rintro ⟨y,P,hy,hP,ge⟩
    have start : startingMask (l ∘ ![x,y]) ξ = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      rw [mem_startingMask]
      fin_cases i
      · exact hx
      · exact Stamp.project_eq_none.mp hy
    have law := u.1.blocks P _ hP ξ (Order.lt_succ ξ)
    rw [start] at law
    exact (ENat.natCast_le_natCast.mpr ge).trans (row_le_offset law (Finset.mem_univ 0))
  intro ge
  obtain ⟨C,oc⟩ := singleton_occurs u.1 x
  have eq : l x = C.label 0 := oc.2 0
  have h0 : 0 ∈ startingMask C.label ξ := mem_startingMask.mpr (eq ▸ hx)
  have g0 : C.atGrade ξ = C.tables.row (startingMask C.label ξ) 0 := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) (C.tables.row_le_grade h0)
    rw [Subsingleton.elim i 0]
  let d : ℕ+ := ⟨max (C.atGrade ξ) n, (g0 ▸ C.tables.row_pos h0 : 0 < C.atGrade ξ).trans_le (le_max_left ..)⟩
  have le : ↑d.val ≤ (C.label 0).offset ξ := by
    change ((max (C.atGrade ξ) n : ℕ) : ℕ∞) ≤ _
    rcases le_total (C.atGrade ξ) n with le | le
    · rw [max_eq_right le,← eq]; exact ge
    · rw [max_eq_left le,g0]; exact row_le_offset (C.blocks ξ (Order.lt_succ ξ)) h0
  obtain ⟨P,h,hf,lab,row⟩ := probe_pair (mem_startingMask.mp h0) d (le_max_left ..) le
  obtain ⟨ys,name,stamps⟩ := u.2 1 C.base 1 P h.fits
    (by unfold Fixed carrier at hf; rw [Finset.map_eq_image] at hf; exact hf)
    _ oc.1 (fun i => (oc.2 i).trans (h.label i))
  have tuple : Fin.append (fun _ : Fin 1 => x) ys = ![x,ys 0] := by
    funext i
    fin_cases i <;> rfl
  rw [tuple] at name stamps
  exact ⟨ys 0,P.base,by change (l (![x,ys 0] 1)).project ξ = none
                        rw [stamps,lab]; simp [Stamp.project],name,(le_max_right ..).trans_eq row⟩

end VCSimpler.Reading
