module

public import VCSimpler.RecordView

/-! # The unlabelled directed graph classifies countable models

The isomorphism of directed graphs supplies the tests at the smaller
terminal height. The isomorphism of the original models can be different.
-/

@[expose] public section

namespace VCSimpler.Reading

open Chart Context Coding FirstOrder FirstOrder.Language

universe u
variable {M N : Type u} [chartLanguage.Structure M] [chartLanguage.Structure N]
  {ξ : Ordinal.{0}} {l : M → Stamp} {k : N → Stamp} {x y : M}

private theorem grade_eq {d j} (r : Receiver ξ l) (a : Grade x d) (b : Grade x j) :
    d = j := by
  have p := (pathSize_iff r _ _).mpr a
  have q := (pathSize_iff r _ _).mpr b
  have hd := (p d).symm.trans (q d)
  have hj := (p j).symm.trans (q j)
  omega

theorem asymmetric (r : Receiver ξ l) (x y : M) :
    Arrow x y ↔ Edge x y ∧ ¬ Edge y x := by
  refine ⟨fun a => ⟨.inl a,?_⟩,fun ⟨e,n⟩ => e.resolve_right fun b => n (.inr b.symm)⟩
  obtain ⟨d,gy,gx,_⟩ := a
  rintro (⟨j,px,py,_⟩ | ⟨j,py,px,_⟩ | ⟨j,px,py,_⟩) <;>
    have := grade_eq r gy py <;> have := grade_eq r gx px <;> omega

theorem symmetric (r : Receiver ξ l) (x y : M) :
    Link x y ↔ Edge x y ∧ Edge y x :=
  ⟨fun a => ⟨.inr a,.inr a.symm⟩,
    fun ⟨e,b⟩ => e.resolve_left fun a => ((asymmetric r x y).mp a).2 b⟩

def SameForest (f : M ≃ N) := ∀ x y, Edge x y ↔ Edge (f x) (f y)

variable {f : M ≃ N}

theorem SameForest.symm (e : SameForest f) : SameForest f.symm := by
  intro x y
  simpa using (e (f.symm x) (f.symm y)).symm

namespace SameForest

variable (e : SameForest f) (r : Receiver ξ l) (s : Receiver ξ k)
include e r s

theorem arrow (x y : M) : Arrow x y ↔ Arrow (f x) (f y) := by
  rw [asymmetric r,asymmetric s,e,e]

theorem grade (x : M) (d : ℕ) : Grade x d ↔ Grade (f x) d := by
  rw [← pathSize_iff r,← pathSize_iff s]
  have fw (i : ℕ) (x : M) :
      Forward (fun _ => True) i x ↔ Forward (fun _ => True) i (f x) := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih =>
      simp only [Forward,true_and]
      rw [← f.exists_congr_right]
      exact exists_congr fun y => and_congr (e.arrow r s _ _) (ih y)
  simp only [PathSize,fw]

theorem survives (α : Ordinal.{0}) (x : M) : Survives α x ↔ Survives α (f x) := by
  induction α using WellFoundedLT.induction generalizing x with
  | ind α ih =>
    rw [Survives, Survives]
    refine forall_congr' fun β => forall_congr' fun lt => ?_
    rw [← f.exists_congr_right]
    exact exists_congr fun y => and_congr (e.arrow r s _ _) (ih β lt y)

theorem top (x : M) : l x = none ↔ k (f x) = none := by
  rw [← survives_top r,← survives_top s,e.survives r s]

theorem offset {x : M} (h : l x = none) :
    limiting ξ l x = limiting ξ k (f x) := by
  obtain ⟨d,g⟩ := grade_exists r x
  have b := (e.grade r s _ _).mp g
  have h' := (e.top r s x).mp h
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rcases le_total n d with sm | high
  · exact iff_of_true ((ENat.natCast_le_natCast.mpr sm).trans (g.le r h))
      ((ENat.natCast_le_natCast.mpr sm).trans (b.le s h'))
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le high
  rw [← survives_round r h g, ← survives_round s h' b,e.survives r s]

theorem continues : Reaches M (Order.succ ξ) ↔ Reaches N (Order.succ ξ) := by
  rw [reaches_succ_iff r,reaches_succ_iff s]
  refine forall_congr' fun n => ?_
  rw [← f.exists_congr_right]
  refine exists_congr fun x => ?_
  rw [← e.top r s]
  exact and_congr_right fun hx => by rw [e.offset r s hx]

theorem bound_le : gradeBound ξ l ≤ gradeBound ξ k := by
  apply iSup_le
  intro C
  by_cases h : 0 < C.topGrade
  · let d : ℕ+ := ⟨C.topGrade,h⟩
    obtain ⟨xs,o⟩ := r.has_point d C.grade_le_bound
    have g : Grade (xs 0) d.val := by
      refine ⟨(topPoint ξ d).base,?_,Uniform.grade d ⟨0, Finset.mem_univ 0⟩⟩
      convert o.1 using 1
      funext i
      rw [Subsingleton.elim i 0]
    have t := (e.top r s (xs 0)).mp (o.2 0)
    exact (((e.grade r s _ _).mp g).le s t).trans (limiting_le s.1 t)
  · simp [Nat.eq_zero_of_not_pos h]

theorem record {t z} (a : Records ξ l t) (b : Records ξ k z) : t = z := by
  have eq := le_antisymm (e.bound_le r s) (e.symm.bound_le s r)
  have flat : ConstantRow ξ l ↔ ConstantRow ξ k := by
    unfold ConstantRow
    rw [← f.forall_congr_right]
    refine forall_congr' fun x => ?_
    rw [← e.top r s]
    exact forall_congr' fun h => by rw [e.offset r s h,eq]
  have star : HasStar l ↔ HasStar k := by
    unfold HasStar
    rw [← f.exists_congr_right]
    refine exists_congr fun x => and_congr (e.top r s x) (not_congr ?_)
    rw [← f.exists_congr_right]
    exact exists_congr fun y => and_congr (by rw [symmetric r,symmetric s,e,e]) (e.top r s y)
  apply tagView_injective
  rw [a.view r,b.view s,eq,flat,star]

end SameForest

theorem SameForest.height_le {η} (e : SameForest f) (r : Receiver ξ l)
    (s : Receiver η k) (stop : ¬ Reaches N (Order.succ η)) : ξ ≤ η := by
  by_contra! lt
  exact stop ((e.continues (receiver_project r lt.le) s).mp
    (Reaches.below ⟨_,r⟩ (Order.succ_le_of_lt lt)))

theorem SameForest.iso [Countable M] [Countable N] (e : SameForest f)
    (a : Reaches M 0) (b : Reaches N 0) : Nonempty (M ≃[chartLanguage] N) := by
  obtain ⟨ξ,_,⟨l,r⟩,u⟩ := exists_last_stage a
  obtain ⟨η,_,⟨k,s⟩,v⟩ := exists_last_stage b
  have eq := le_antisymm (e.height_le r s v) (e.symm.height_le s r u)
  subst η
  obtain ⟨t,ht⟩ := terminal_record r u
  obtain ⟨z,hz⟩ := terminal_record s v
  exact (iso_iff_record r s ht hz).mpr (e.record r s ht hz)

private theorem edge_map (g : M ≃[chartLanguage] N) {x y : M} (a : Edge x y) :
    Edge (g x) (g y) := by
  have grade {x : M} {d} (h : Grade x d) : Grade (g x) d := by
    obtain ⟨A,p,eq⟩ := h
    exact ⟨A,(g.map_rel A (fun _ => x)).mpr p,eq⟩
  have pair {x y : M} {P : BaseChart 2} (h : Names P ![x,y]) :
      Names P ![g x,g y] := by
    have eq : g ∘ ![x,y] = ![g x,g y] := by funext i; fin_cases i <;> rfl
    rw [← eq]
    exact (g.map_rel P _).mpr h
  have loose {x y : M} (h : Loose x y) : Loose (g x) (g y) := by
    obtain ⟨d,u,v,P,p,b⟩ := h
    exact ⟨d,grade u,grade v,P,pair p,b⟩
  rcases a with ⟨d,u,v,P,p,b⟩|h
  · exact .inl ⟨d,grade u,grade v,P,pair p,b⟩
  · exact .inr (Or.imp loose loose h)

/-- The forward implication uses the original isomorphism. The converse
uses only the directed edges and can produce a different bijection. -/
theorem forest_classifies [Countable M] [Countable N]
    (a : SentenceInf.Realize Coding.sentence M) (b : SentenceInf.Realize Coding.sentence N) :
    Nonempty (M ≃[chartLanguage] N) ↔ ∃ f : M ≃ N, ∀ x y, Edge x y ↔ Edge (f x) (f y) := by
  constructor
  · rintro ⟨g⟩
    exact ⟨g.toEquiv,fun x y => ⟨edge_map g,fun h => by
      change Edge (g x) (g y) at h
      simpa using edge_map g.symm h⟩⟩
  · rintro ⟨f,e⟩
    exact SameForest.iso e ⟨_,receiver_zero_iff.mpr a⟩ ⟨_,receiver_zero_iff.mpr b⟩

end VCSimpler.Reading
