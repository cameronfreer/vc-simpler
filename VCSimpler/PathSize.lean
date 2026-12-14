module

public import VCSimpler.Pruning

/-! # Reading the singleton grades using arrows in the other direction -/

@[expose] public section

namespace VCSimpler.Reading

open Chart Context Coding Tables

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}
  {x : M} {d : ℕ}

theorem Grade.pos (r : Receiver ξ l) (hx : l x = none) (g : Grade x d) : 0 < d := by
  obtain ⟨A,o,rfl⟩ := g.chart r hx
  have h : 0 ∈ finalTop A.label := mem_finalTop.mpr ((o.2 0).symm.trans hx)
  exact (A.tables.row_pos h).trans_le (A.tables.row_le_grade h)

/-- Over the higher endpoint this arrow is compulsory. -/
theorem outgoing (r : Receiver ξ l) (hx : l x = none) (g : Grade x (d+1)) (pos : 0 < d) :
    ∃ y, Arrow x y ∧ l y = none ∧ Grade y d := by
  obtain ⟨A,o,ga⟩ := g.chart r hx
  let a : ℕ+ := ⟨d,pos⟩
  let Y := topPoint ξ a
  let f := Fin.castAddEmb (n := 0) 1
  obtain ⟨P,s⟩ := strip (Generic.empty_embeds Y (emptyMap 1)) (Generic.empty_embeds A f) False
  have flat : A.Flat := fun i hi => le_antisymm (A.tables.row_le_grade hi)
    (Finset.sup_le fun j _ => by rw [Subsingleton.elim j i])
  have fixed := s.right_min (.inr ⟨(topPoint_grade ξ a).le.trans ((Nat.le_succ d).trans_eq ga.symm),
    fun m => (Nat.succ_ne_zero d) (ga.symm.trans ((fixed_empty_iff A f).mp m)),flat⟩)
  obtain ⟨zs,c,eq⟩ := r.one.extend r.1 s.right (fun _ => fixed) le_top o
  have pts : finalTop P.label = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    fin_cases j
    · exact mem_finalTop.mpr (s.left.label 0).symm
    · exact mem_finalTop.mpr ((s.right.label 0).symm.trans ((o.2 0).symm.trans hx))
  have name : Names Y.base (fun _ => zs 0) := by
    convert (c.pull r.1 s.left).1 using 1
    funext j
    rw [Subsingleton.elim j 0]
    rfl
  have gy : Grade (zs 0) d := ⟨Y.base,name,Uniform.grade a ⟨0, Finset.mem_univ 0⟩⟩
  have z : zs 1 = x := congrFun eq 0
  have names : Names P.base ![zs 0,x] := by
    convert c.1 using 1
    funext j
    fin_cases j
    · rfl
    · exact z.symm
  refine ⟨zs 0,⟨d,gy,g,P.base,names,?_⟩,(c.2 0).trans (mem_finalTop.mp (by rw [pts]; simp)),gy⟩
  unfold Fixed at fixed
  rw [pts, show carrier (donorInclusion (emptyMap 1) 1) = {1} by decide] at fixed
  exact fixed

/-- There is a path of i arrows starting at x in T. -/
def Forward (T : M → Prop) : ℕ → M → Prop
  | 0 => T
  | i+1 => fun x => T x ∧ ∃ y, Arrow x y ∧ Forward T i y

theorem Forward.mem {T : M → Prop} {i : ℕ} (h : Forward T i x) : T x := by
  cases i with
  | zero => exact h
  | succ => exact h.1

theorem forward_iff (r : Receiver ξ l) (hx : l x = none) (g : Grade x d) (i : ℕ) :
    Forward (fun z => l z = none) i x ↔ i < d := by
  induction i generalizing x d with
  | zero => exact iff_of_true hx (g.pos r hx)
  | succ i ih =>
    constructor
    · rintro ⟨_,y,a,h⟩
      obtain ⟨j,gy,gx,_⟩ := a
      rw [g.unique r hx gx]
      exact Nat.succ_lt_succ ((ih h.mem gy).mp h)
    · intro lt
      cases d with
      | zero => omega
      | succ j =>
        obtain ⟨y,a,hy,b⟩ := outgoing r hx g (by omega)
        exact ⟨hx,y,a,(ih hy b).mpr (by omega)⟩

/-- Counts vertices, so a sink has size one. -/
def PathSize (x : M) (d : ℕ) := ∀ i, Forward (fun _ => True) i x ↔ i < d

theorem pathSize_iff (r : Receiver ξ l) (x : M) (d : ℕ) :
    PathSize x d ↔ Grade x d := by
  have z : Receiver 0 (fun _ : M => none) := by
    have eq : (fun x => (l x).project 0) = fun _ => none := by
      funext t
      rcases l t with _ | ⟨β,n⟩ <;> simp [Stamp.project]
    exact eq ▸ receiver_project r (show 0 ≤ ξ from bot_le)
  have read {j} (g : Grade x j) : PathSize x j := by
    simpa [PathSize] using forward_iff z (x := x) rfl g
  refine ⟨fun h => ?_,read⟩
  obtain ⟨j,g⟩ := grade_exists r x
  have e := read g
  have ld := (h d).symm.trans (e d)
  have lj := (h j).symm.trans (e j)
  rwa [show d = j by omega]

/-- Both tests on the left use just one directed graph. -/
theorem forest_stamp {β : Ordinal.{0}} (r : Receiver ξ l) (lt : β < ξ) (x : M) (n : ℕ+) :
    (∃ d i : ℕ, PathSize x d ∧ ErasedAt (Ordinal.omega0 * β + i) x ∧ n.val = d+i) ↔
      l x = some (β,n) := by
  constructor
  · rintro ⟨d,i,h,er,hn⟩
    obtain ⟨j,e,hj⟩ := (read_stamp r lt ((pathSize_iff r x d).mp h) i).mp er
    exact (Subtype.ext (hj.trans hn.symm) : j = n) ▸ e
  · intro h
    obtain ⟨d,g⟩ := grade_exists r x
    let p := fun z => (l z).project β
    have v := receiver_project r (Order.succ_le_of_lt lt)
    have hx : p x = none := by simp [p,h,Stamp.project]
    have ge := g.le (receiver_project r lt.le) hx
    have eq := successor_offset v (l := p) (fun z => Stamp.project_project (Order.le_succ β) (l z)) hx
    rw [← eq] at ge
    have dn : d ≤ n.val := by simpa [h,Stamp.project,Stamp.offset] using ge
    exact ⟨d,n.val-d,(pathSize_iff r x d).mpr g,
      (read_stamp r lt g _).mpr ⟨n,h,by omega⟩,by omega⟩

end VCSimpler.Reading
