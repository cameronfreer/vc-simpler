module

public import VCSimpler.CanonicalReceiver

/-! # The least block decides whether the hierarchy advances -/

public section

namespace VCSimpler.Reading

open Context Ordinal

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l q : M → Stamp}

theorem successor_unbounded (v : Receiver (Order.succ ξ) q)
    (proj : ∀ x, (q x).project ξ = l x) : gradeBound ξ l = ⊤ := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  let d : ℕ+ := ⟨n+1,Nat.succ_pos _⟩
  obtain ⟨xs,hn,hs⟩ := successor_singleton v d
  let D := Uniform.departing (Fin 1) d (Order.lt_succ ξ)
  let C : Context ξ l := ⟨1,D.project ξ (Order.le_succ ξ),xs,hn,
    fun i => (proj _).symm.trans (congrArg (Stamp.project ξ) (hs i))⟩
  have hg : C.topGrade = n+1 := Uniform.grade d (B := finalTop C.chart.label)
    ⟨0,mem_finalTop.mpr (by simp [C,D,Chart.project,Uniform.departing,Stamp.project])⟩
  exact iff_of_true ((ENat.natCast_le_natCast.mpr ((Nat.le_succ n).trans_eq hg.symm)).trans
    C.grade_le_bound) le_top

/-- One departure forces every finite observation of every other offset.
All claims here are on the original carrier, with no game or pair test. -/
theorem successor_offset (v : Receiver (Order.succ ξ) q) (proj : ∀ x, (q x).project ξ = l x)
    {x} (hx : l x = none) : (q x).offset ξ = limiting ξ l x := by
  have law : Lawful ξ l := (funext proj) ▸ lawful_project v.1 (Order.le_succ ξ)
  obtain ⟨y,hy⟩ := successor_departs v 1
  obtain ⟨A,ha⟩ := exists_cover law ![x,y]
  obtain ⟨i,hi⟩ := ha (Set.mem_range_self 0)
  obtain ⟨j,hj⟩ := ha (Set.mem_range_self 1)
  change A.point i = x at hi
  change A.point j = y at hj
  have ti := mem_finalTop.mpr ((A.occurs.2 i).symm.trans ((congrArg l hi).trans hx))
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  obtain ⟨B,ab,cap⟩ := A.approximate law n
  obtain ⟨C,bc,gt⟩ := B.higher law (successor_unbounded v proj) (n+1)
  have off := v.1.blocks _ _ C.occurs.1 ξ (Order.lt_succ ξ)
  have start : startingMask (q ∘ C.point) ξ = finalTop C.chart.label := by
    ext t; simp only [mem_startingMask,mem_finalTop,Function.comp_apply,← Stamp.project_eq_none,proj,C.occurs.2]
  rw [start] at off
  have ac := ab.trans bc
  have cy := (point_inclusion ac j).trans hj
  have tx := mem_finalTop.mpr ((C.occurs.2 (inclusion ac i)).symm.trans
    ((congrArg l ((point_inclusion ac i).trans hi)).trans hx))
  have ty := mem_finalTop.mpr ((C.occurs.2 (inclusion ac j)).symm.trans
    ((proj _).symm.trans (Stamp.project_eq_none.mpr (cy ▸ hy ▸ le_rfl))))
  have low : (q (C.point (inclusion ac j))).offset ξ < C.topGrade := by
    rw [cy,hy]; simpa [Stamp.offset] using (Nat.succ_le_succ (Nat.zero_le n)).trans_lt gt
  have row := C.chart.tables.low_forces_row off ty low _ tx
  have eq := cap C bc i ti
  rw [← point_inclusion ac i,C.local_point law,← row,point_inclusion,hi,min_assoc] at eq
  erw [min_eq_right (ENat.natCast_le_natCast.mpr ((Nat.lt_of_succ_lt gt).le))] at eq
  exact min_eq_right_iff.symm.trans ((congrArg (· = (n : ℕ∞)) eq).to_iff.trans min_eq_right_iff)

theorem receiver_unique {r : M → Stamp} (u : Receiver ξ l) (v : Receiver ξ r) : l = r := by
  induction ξ using Ordinal.limitRecOn generalizing l r with
  | zero =>
    have empty (s : Stamp) : s.project 0 = none := by
      rcases s with _ | ⟨β,m⟩ <;> simp [Stamp.project]
    exact funext fun x => (u.1.visible x).symm.trans ((empty _).trans ((empty _).symm.trans (v.1.visible x)))
  | add_one α ih =>
    have eq := ih (receiver_project u (Order.le_succ α)) (receiver_project v (Order.le_succ α))
    funext x
    apply Stamp.successor_ext (u.1.visible _) (v.1.visible _) (congrFun eq x)
    intro h
    have top := Stamp.project_eq_none.mpr h
    exact (successor_offset u (fun _ => rfl) top).trans
      (successor_offset v (congrFun eq.symm) top).symm
  | limit α hl ih =>
    funext x
    obtain ⟨j,hj⟩ := Stamp.finite_visible hl (fun t : Bool => if t then l x else r x)
      (fun t => by cases t <;> simp [u.1.visible,v.1.visible])
    simpa only [show (l x).project j = l x by simpa using hj true,
      show (r x).project j = r x by simpa using hj false] using congrFun
        (ih j j.property (receiver_project u j.property.le) (receiver_project v j.property.le)) x

end VCSimpler.Reading
