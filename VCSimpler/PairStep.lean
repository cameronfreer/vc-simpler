module

public import VCSimpler.Occurrence
public import VCSimpler.Probe

/-! # Running the hierarchy using just the weights of closed pairs

On the remaining points, give a closed pair the weight of its row at the
chosen endpoint. A probe asks whether some incident weight reaches n.
-/

public section

namespace VCSimpler.Reading

open Context Chart

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

/-- A top point has a finite maximum incident weight d. -/
def Peak (l : M → Stamp) (x : M) (d : ℕ) :=
  l x = none ∧ Probe l x d ∧ ¬ Probe l x (d+1)

/-- Each finite peak is exactly the new stamp. An old top with no such
peak stays top, since those are the only possible successor labels. -/
theorem peak_iff_stamp {q : M → Stamp} (v : Receiver (Order.succ ξ) q)
    (proj : ∀ x, (q x).project ξ = l x) (x : M) (d : ℕ+) :
    Peak l x d.val ↔ q x = some (ξ,d) := by
  have step (old : (q x).Present ξ) (m) : Probe l x m ↔ (m : ℕ∞) ≤ (q x).offset ξ :=
    (funext proj) ▸ probe_iff v old m
  constructor
  · rintro ⟨hx,lo,hi⟩
    have old := Stamp.project_eq_none.mp ((proj x).trans hx)
    rw [step old] at lo hi
    rcases Stamp.offset_at_successor (v.1.visible x) old with h | ⟨e,h⟩
    · simp [h,Stamp.offset] at hi
    · simp only [h,Stamp.offset, ↓reduceIte,ENat.natCast_le_natCast] at lo hi
      rw [h,show e = d from Subtype.ext (le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge hi)) lo)]
  · intro hx
    have old : (q x).Present ξ := by rw [hx]; exact le_rfl
    refine ⟨(proj x).symm.trans (Stamp.project_eq_none.mpr old),?_⟩
    rw [step old,step old,hx]
    simp only [Stamp.offset, ↓reduceIte,ENat.natCast_le_natCast]
    exact ⟨le_rfl,Nat.not_succ_le_self _⟩

/-- Pair weights recover the least block even at the last level. At the singleton
grade use double protection. Above it the singleton cannot determine. -/
theorem probe_iff_limiting (r : Receiver ξ l) {x : M} (hx : l x = none) (n : ℕ) :
    Probe l x n ↔ (n : ℕ∞) ≤ limiting ξ l x := by
  constructor
  · rintro ⟨y,P,hy,name,le⟩
    let C : Context ξ l := ⟨_,r.1.namedChart P _ name,_,name,fun _ => rfl⟩
    have top : finalTop C.chart.label = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      fin_cases i
      · exact mem_finalTop.mpr hx
      · exact mem_finalTop.mpr hy
    have h := (C.limiting_lawful r.1).row_le (mem_finalTop.mpr
      (show C.chart.label 0 = none from hx))
    rw [top] at h
    exact (ENat.natCast_le_natCast.mpr le).trans h
  intro le
  obtain ⟨A,o⟩ := singleton_occurs r.1 x
  have top (i : Fin 1) : A.label i = none := (o.2 i).symm.trans hx
  have g (i : Fin 1) : A.topGrade = A.tables.row (finalTop A.label) i := by
    refine le_antisymm (Finset.sup_le fun j _ => ?_) (A.tables.row_le_grade (mem_finalTop.mpr (top i)))
    rw [Subsingleton.elim j i]
  have pos := (A.tables.row_pos (mem_finalTop.mpr (top 0))).trans_eq (g 0).symm
  have flat : A.Flat := fun i _ => (g i).symm
  rcases le_or_gt n A.topGrade with small | high
  · let f := emptyMap 1
    let t := Fin.castAddEmb (n := 0) 1
    obtain ⟨P,s⟩ := strip (Generic.empty_embeds A f) (Generic.empty_embeds A t) True
    have fixed := s.left_min (.inr ⟨trivial,le_rfl,
      fun h => pos.ne' ((fixed_empty_iff _ _).mp h),flat⟩)
    exact probe_of_pair ((s.left.label 0).symm.trans (top 0))
      ((s.right.label 0).symm.trans (top 0))
      (small.trans_eq (s.left.fixed_grade fixed)) ((s.left.fixed_flat fixed).mp flat)
      (r.one _ _ P s.left (fun _ => fixed) le_top _ o)
  let d : ℕ+ := ⟨n,pos.trans high⟩
  obtain ⟨P,h,lab,grade,u,_⟩ := uniform_extension A d high.le
  apply probe_of_pair ((h.label 0).symm.trans (top 0)) lab grade.ge u
  let B : Context ξ l := ⟨_,A,_,o⟩
  have full := le.trans (limiting_le r.1 hx)
  apply (r.occurs_one_iff h o).mpr
  refine ⟨grade.symm ▸ full,⟨_,.inr (fun _ _ => rfl),fun _ _ => (min_eq_right ?_).symm⟩,
    fun det => False.elim (high.not_ge (ENat.natCast_le_natCast.mp
      (full.trans_eq (B.determining_grade r.1 det))))⟩
  change (P.topGrade : ℕ∞) ≤ limiting ξ l x
  rwa [grade]

theorem peak_iff_limiting (r : Receiver ξ l) (x : M) (d : ℕ) :
    Peak l x d ↔ l x = none ∧ limiting ξ l x = d := by
  unfold Peak
  apply and_congr_right
  intro hx
  rw [probe_iff_limiting r hx,probe_iff_limiting r hx]
  cases limiting ξ l x using ENat.recTopCoe with
  | top => simp
  | coe k => simp only [ENat.natCast_le_natCast,ENat.natCast_inj]; omega

theorem reaches_succ_iff_peaks (u : Receiver ξ l) :
    Reaches M (Order.succ ξ) ↔ ∀ n : ℕ, ∃ x d, n < d ∧ Peak l x d := by
  rw [reaches_succ_iff u]
  constructor
  · intro h n
    obtain ⟨x,top,lt,fin⟩ := h n
    have eq := (ENat.natCast_toNat fin.ne).symm
    exact ⟨x,_,ENat.natCast_lt_natCast.mp (lt.trans_eq eq),(peak_iff_limiting u _ _).mpr ⟨top,eq⟩⟩
  · intro h n
    obtain ⟨x,d,gt,p⟩ := h n
    obtain ⟨top,eq⟩ := (peak_iff_limiting u x d).mp p
    exact ⟨x,top,eq.symm ▸ ENat.natCast_lt_natCast.mpr gt,eq.symm ▸ ENat.natCast_lt_top _⟩

end VCSimpler.Reading
