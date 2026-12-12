module

public import VCSimpler.UniformExtension
public import VCSimpler.ProjectReceiver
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

/-- A uniform top pair of grade at least n witnesses the probe. -/
theorem probe_of_pair {x : M} {n} {P : Chart (Fin 2) ξ}
    (top : P.label 0 = none) (other : P.label 1 = none) (ge : n ≤ P.topGrade) (flat : P.Flat)
    (o : ∃ ys : Fin 1 → M, Occurs l P (Fin.append (fun _ : Fin 1 => x) ys)) : Probe l x n := by
  obtain ⟨ys,name,stamps⟩ := o
  have all : finalTop P.label = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    fin_cases i
    · exact mem_finalTop.mpr top
    · exact mem_finalTop.mpr other
  have row := flat 0 (mem_finalTop.mpr top)
  rw [all] at row
  have tuple : Fin.append (fun _ : Fin 1 => x) ys = ![x,ys 0] := by
    funext i; fin_cases i <;> rfl
  rw [tuple] at name stamps
  exact ⟨ys 0,P.base,(stamps 1).trans other,name,ge.trans_eq row.symm⟩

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
  let A := C.project ξ (Order.le_succ ξ)
  have large : A.topGrade ≤ d.val := by
    unfold topGrade A; rw [C.top_after_projection]; exact le_max_left ..
  obtain ⟨P,h,lab,grade,flat,_⟩ := uniform_extension A d large
  have root (i : Fin 1) : (l x).project ξ = P.label (Fin.castAdd 1 i) :=
    (congrArg (Stamp.project ξ) (oc.2 i)).trans (h.label i)
  have cap : CapTest (n := 1) (k := 1) P (l ∘ fun _ : Fin 1 => x) := by
    refine ⟨_,Or.inr (fun _ _ => rfl),fun i _ => (min_eq_right ?_).symm⟩
    change (P.topGrade : ℕ∞) ≤ (l x).offset ξ
    rwa [grade,eq]
  exact probe_of_pair ((root 0).symm.trans (Stamp.project_eq_none.mpr hx)) lab
    ((le_max_right ..).trans_eq grade.symm) flat ((occurs_iff_cap u (D := P) h.fits oc.1 root).mpr cap)

end VCSimpler.Reading
