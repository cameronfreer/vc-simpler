module

public import VCSimpler.Links

/-! # Three observable tests identify a terminal record -/

@[expose] public section

namespace VCSimpler.Reading

open Chart Context

universe u
variable {M : Type u} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}
  {t : Tag}

/-- Does every old top attain the grade bound? Includes the empty top. -/
def ConstantRow (ξ : Ordinal.{0}) (l : M → Stamp) :=
  ∀ x, l x = none → limiting ξ l x = gradeBound ξ l

theorem generic_constant (r : Receiver ξ l) {K} (h : Records ξ l (.inr K)) :
    ConstantRow ξ l := by
  intro x hx
  refine le_antisymm (limiting_le r.1 hx) (iSup_le fun C => ?_)
  obtain ⟨d,g⟩ := grade_exists r x
  obtain ⟨A,o,ga⟩ := g.chart r hx
  rcases le_or_gt C.topGrade d with le | gt
  · exact (ENat.natCast_le_natCast.mpr le).trans (g.le r hx)
  let j : ℕ+ := ⟨C.topGrade,Nat.zero_lt_of_lt gt⟩
  obtain ⟨E,e,gr,_,test⟩ := uniform_question.{u} A j (ga.le.trans gt.le)
  have bound : ↑E.topGrade ≤ K := by rw [gr]; exact C.grade_le_bound.trans_eq h.1
  have copy := (h.2 _ _ _ o (Set.empty_subset _) 1 E e.fits e.label).mpr bound
  exact ((test r o).mp copy).2.1 0 (mem_finalTop.mpr ((o.2 0).symm.trans hx))

theorem constant_iff_flat (r : Receiver ξ l) (A : Context ξ l)
    (det : Determines l (Set.range A.point) ξ) : ConstantRow ξ l ↔ A.chart.Flat := by
  constructor
  · intro flat i hi
    have eq := flat _ ((A.occurs.2 i).trans (mem_finalTop.mp hi))
    rw [A.limiting_fixed r.1 det i hi,A.determining_grade r.1 det] at eq
    exact ENat.natCast_inj.mp eq
  · intro flat x hx
    obtain ⟨D,o⟩ := singleton_occurs r.1 x
    let X : Context ξ l := ⟨_,D,_,o⟩
    let := directed r.1
    obtain ⟨C,ac,xc⟩ := exists_ge_ge A X
    have dc := (determines_factor r.1 ac).mp det |>.1
    obtain ⟨i,rfl⟩ := xc (show x ∈ Set.range X.point from ⟨0,rfl⟩)
    have h := mem_finalTop.mpr ((C.occurs.2 i).symm.trans hx)
    rw [C.limiting_fixed r.1 dc i h,C.determining_grade r.1 dc,
      (seed_flat r ac det).mp flat i h]
    rfl

def tagView : Tag → ℕ∞ × Prop × Prop
  | .inl (j,b) => (j,b = true,b = true)
  | .inr K => (K,True,False)

theorem tagView_injective : Function.Injective tagView := by
  rintro (⟨j,b⟩|K) (⟨n,c⟩|L) <;> try cases b
  all_goals try cases c
  all_goals simp [tagView]

theorem Records.view (r : Receiver ξ l) (h : Records ξ l t) :
    tagView t = (gradeBound ξ l, ConstantRow ξ l, HasStar l) := by
  have star : HasStar l ↔ ∃ j, t = Sum.inl (j,true) := by
    rw [star_iff r]
    exact ⟨fun ⟨j,z⟩ => ⟨j,h.unique r z⟩,fun ⟨j,e⟩ => ⟨j,e ▸ h⟩⟩
  rcases t with ⟨j,b⟩|K
  · obtain ⟨_,A,det,rfl,flat⟩ := h
    simp [tagView,star,determining_grade r.1 A det,constant_iff_flat r A det,flat]
  · simp [tagView,star,h.1,generic_constant r h]

end VCSimpler.Reading
