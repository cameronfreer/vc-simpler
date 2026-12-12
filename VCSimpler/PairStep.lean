module

public import VCSimpler.TerminalAlternative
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

/-- The finite maxima of the remaining pair weights are unbounded exactly
when the next stage exists. On such a step every positive integer occurs. -/
theorem reaches_succ_iff_peaks (u : Receiver ξ l) :
    Reaches M (Order.succ ξ) ↔ ∀ n : ℕ, ∃ x d, n < d ∧ Peak l x d := by
  constructor
  · rintro ⟨q,v⟩ n
    have proj := receiver_unique (receiver_project v (Order.le_succ ξ)) u
    obtain ⟨x,hx⟩ := successor_departs v ⟨n+1,Nat.succ_pos n⟩
    exact ⟨x,n+1,Nat.lt_succ_self _,(peak_iff_stamp v (congrFun proj) x ⟨n+1,Nat.succ_pos n⟩).mpr hx⟩
  · intro peaks
    have high (n : ℕ) : ∃ C : Context ξ l, n < C.topGrade := by
      obtain ⟨x,d,lt,hx,⟨y,P,hy,name,ge⟩,_⟩ := peaks n
      let C : Context ξ l := ⟨_,u.1.namedChart P _ name,_,name,fun _ => rfl⟩
      have top : finalTop C.chart.label = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro i
        fin_cases i
        · exact mem_finalTop.mpr hx
        · exact mem_finalTop.mpr hy
      refine ⟨C,?_⟩
      unfold Context.topGrade
      rw [top]
      exact lt.trans_le (ge.trans (P.val.row_le_grade (Finset.mem_univ 0)))
    by_contra stop
    have bound : gradeBound ξ l = ⊤ := by
      cases eq : gradeBound ξ l using ENat.recTopCoe with
      | top => rfl
      | coe k =>
        obtain ⟨C,lt⟩ := high k
        exact (lt.not_ge (ENat.natCast_le_natCast.mp (C.grade_le_bound.trans_eq eq))).elim
    have generic := terminal_exact u stop (fun A det => by
      obtain ⟨C,ac,lt⟩ := A.higher u.1 bound A.topGrade
      have m := det _ C.chart C.point C.occurs ac
      rw [indices_inclusion u.1 ac] at m
      apply lt.ne
      apply (chart_embeds u.1 ac).fixed_grade
      simpa only [Fixed,carrier,Finset.map_eq_image] using! m)
    -- An unbounded terminal supplies a uniform pair of arbitrarily high weight at x.
    obtain ⟨x,d,_,hx,_,fail⟩ := peaks 0
    obtain ⟨A,occ⟩ := singleton_occurs u.1 x
    let j : ℕ+ := ⟨max A.topGrade (d+1),Nat.zero_lt_succ d |>.trans_le (le_max_right ..)⟩
    obtain ⟨P,h,lab,grade,flat,_⟩ := uniform_extension A j (le_max_left ..)
    apply fail
    apply probe_of_pair ((h.label 0).symm.trans ((occ.2 0).symm.trans hx)) lab
      ((le_max_right ..).trans_eq grade.symm) flat
    exact (generic _ A _ occ (Set.empty_subset _) 1 P h.fits h.label).mpr (by rw [bound]; exact le_top)

end VCSimpler.Reading
