module

public import VCSimpler.Sharpness
public import VCSimpler.CountableDegrees
public import VCSimpler.Descriptions

/-! # The exact terminal census

The left tag stores a positive determining grade and the flatness of a
determining root. The right tag stores a generic bound. Empty top always
uses the right tag. This removes the ambiguity of arbitrary descriptions.
-/

@[expose] public section

namespace VCSimpler.Reading

open Chart Context Ordinal TauCeti UncountableModel FirstOrder FirstOrder.Language

universe u
variable {M N : Type u} [chartLanguage.Structure M] [chartLanguage.Structure N]
  {ξ : Ordinal.{0}} {l : M → Stamp} {k : N → Stamp} {t t' : Tag}

/-- Exactly the entries in the terminal table. -/
def Admissible (ξ : Ordinal.{0}) : Tag → Prop
  | .inr K => 0 < ξ ∨ 1 ≤ K
  | .inl (j,b) => 0 < j ∧ (b = false → 1 < j)

def Records (ξ : Ordinal.{0}) (l : M → Stamp) : Tag → Prop
  | .inr K => gradeBound ξ l = K ∧ ExactAbove l ∅ (boundedClass ξ K)
  | .inl (j,b) => 0 < j ∧ ∃ C : Context ξ l, Determines l (Set.range C.point) ξ ∧
      C.topGrade = j ∧ (C.chart.Flat ↔ b = true)

theorem Records.key (h : Records ξ l t) : ∃ a : Key ξ, HasKey l a ∧ tag a = t := by
  classical
  rcases t with ⟨j,b⟩|K
  · obtain ⟨_,C,det,rfl,hf⟩ := h
    refine ⟨.inl ⟨C.size,C.chart⟩,⟨C.point,C.occurs,det⟩,?_⟩
    cases b <;> simp_all [tag,Context.topGrade]
  · exact ⟨.inr K,h.2,rfl⟩

theorem Records.admissible (r : Receiver ξ l) (h : Records ξ l t) : Admissible ξ t := by
  rcases t with ⟨j,b⟩|K
  · obtain ⟨pos,A,_,rfl,hf⟩ := h
    refine ⟨pos,fun hb => ?_⟩
    by_contra! small
    have flat : A.chart.Flat := fun i hi =>
      le_antisymm (A.chart.tables.row_le_grade hi)
        (small.trans (A.chart.tables.row_pos hi))
    exact Bool.false_ne_true (hb.symm.trans (hf.mp flat))
  · refine or_iff_not_imp_left.mpr fun hz => ?_
    have := r.1.infinite
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    obtain ⟨A,o⟩ := singleton_occurs r.1 x
    have old : A.label 0 = none := by
      have e := A.visible 0
      have z : ξ = 0 := le_antisymm (le_of_not_gt hz) bot_le
      rw [← e]
      apply Stamp.project_eq_none.mpr
      cases A.label 0 with
      | none => trivial
      | some v => exact z ▸ (show (0 : Ordinal.{0}) ≤ v.1 from bot_le)
    have pos := (A.tables.row_pos (mem_finalTop.mpr old)).trans_le
      (A.tables.row_le_grade (mem_finalTop.mpr old))
    exact (show (1 : ℕ∞) ≤ A.topGrade by exact_mod_cast pos).trans (o.bound.trans_eq h.1)

theorem zero_generic (r : Receiver ξ l) (z : gradeBound ξ l = 0) : Records ξ l (.inr 0) := by
  refine ⟨z,?_⟩
  intro n A xs o _ m D fit labs
  refine ⟨fun ⟨_,occ⟩ => occ.bound.trans_eq z,fun le => ?_⟩
  have eq : D.topGrade = 0 := by
    change (D.topGrade : ℕ∞) ≤ 0 at le
    simpa using le
  refine r.one.finite r.1 (fit.embeds_of_labels labs) (fun _ W hw _ => ?_) le_top o
  rw [(D.tables.grade_eq_zero_iff).mp eq] at hw ⊢
  exact Finset.subset_empty.mp (Tables.subset_of_thin D.legal hw)

theorem terminal_record (r : Receiver ξ l) (stop : ¬ Reaches M (Order.succ ξ)) :
    ∃ t, Records ξ l t := by
  classical
  by_cases z : gradeBound ξ l = 0
  · exact ⟨_,zero_generic r z⟩
  by_cases seed : ∃ C : Context ξ l, Determines l (Set.range C.point) ξ
  · obtain ⟨C,det⟩ := seed
    have pos : 0 < C.topGrade := Nat.pos_of_ne_zero fun eq =>
      z ((determining_grade r.1 C det).trans (by simp [eq]))
    exact ⟨.inl (C.topGrade,decide C.chart.Flat),pos,C,det,rfl,by simp⟩
  push Not at seed
  exact ⟨.inr (gradeBound ξ l),rfl,terminal_exact r stop seed⟩

/-- In a positive generic, every positive root has a free extension of its own grade. -/
theorem generic_free (r : Receiver ξ l) {K} (h : Records ξ l (.inr K))
    (C : Context ξ l) (pos : 0 < C.topGrade) : ¬ Determines l (Set.range C.point) ξ := by
  obtain ⟨E,e,g,_,test⟩ := uniform_question.{u} C.chart ⟨_,pos⟩ le_rfl
  have bound : ↑E.topGrade ≤ K := by rw [g]; exact C.grade_le_bound.trans_eq h.1
  exact ((test r C.occurs).mp ((h.2 _ _ _ C.occurs (Set.empty_subset _) 1 E e.fits e.label).mpr bound)).2.2

theorem Records.terminal (r : Receiver ξ l) (h : Records ξ l t) :
    ¬ Reaches M (Order.succ ξ) := by
  rintro ⟨q,v⟩
  have big := successor_unbounded v (congrFun (receiver_unique (receiver_project v (Order.le_succ ξ)) r))
  rcases t with ⟨j,b⟩|K
  · obtain ⟨_,C,det,_⟩ := h
    exact (ENat.natCast_lt_top _).ne ((determining_grade r.1 C det).symm.trans big)
  obtain ⟨x,top,_,lt⟩ := (reaches_succ_iff r).mp ⟨q,v⟩ 0
  obtain ⟨A,o⟩ := singleton_occurs r.1 x
  let d : ℕ+ := ⟨A.topGrade + (limiting ξ l x).toNat + 1,Nat.succ_pos _⟩
  obtain ⟨E,e,g,_,test⟩ := uniform_question.{u} A d (by dsimp [d]; omega)
  have bound : ↑E.topGrade ≤ K := by rw [← h.1,big]; exact le_top
  have ge := ((test r o).mp ((h.2 _ _ _ o (Set.empty_subset _) 1 E e.fits e.label).mpr bound)).2.1
    0 (mem_finalTop.mpr ((o.2 0).symm.trans top))
  have le := ENat.natCast_le_natCast.mp (ge.trans_eq (ENat.natCast_toNat lt.ne).symm)
  dsimp [d] at le
  omega

private theorem seed_flat (r : Receiver ξ l) {A C : Context ξ l} (ac : A ≤ C)
    (det : Determines l (Set.range A.point) ξ) : A.chart.Flat ↔ C.chart.Flat := by
  have m := det _ C.chart C.point C.occurs ac
  rw [indices_inclusion r.1 ac] at m
  apply (chart_embeds r.1 ac).fixed_flat
  simpa only [Chart.Fixed,Chart.carrier,Finset.map_eq_image] using! m

theorem Records.unique (r : Receiver ξ l) (h : Records ξ l t) (g : Records ξ l t') : t = t' := by
  rcases t with ⟨j,b⟩|K <;> rcases t' with ⟨i,c⟩|L
  · obtain ⟨p,A,da,rfl,fa⟩ := h
    obtain ⟨q,B,db,rfl,fb⟩ := g
    let := directed r.1
    obtain ⟨C,ac,bc⟩ := exists_ge_ge A B
    have same := ENat.natCast_inj.mp ((determining_grade r.1 A da).symm.trans (determining_grade r.1 B db))
    have eq := fa.symm.trans ((seed_flat r ac da).trans ((seed_flat r bc db).symm.trans fb))
    cases b <;> cases c <;> simp_all
  · obtain ⟨p,A,da,rfl,_⟩ := h
    exact (generic_free r g A p da).elim
  · obtain ⟨p,A,da,rfl,_⟩ := g
    exact (generic_free r h A p da).elim
  · exact congrArg Sum.inr (h.1.symm.trans g.1)

theorem Records.transfer (r : Receiver ξ l) (s : Receiver ξ k)
    (a : PotentialIso (L := chartLanguage) M N) (h : Records ξ l t) : Records ξ k t := by
  rcases t with ⟨j,b⟩|K
  · obtain ⟨p,C,d,g,f⟩ := h
    have key : HasKey l (.inl ⟨C.size,C.chart⟩) := ⟨C.point,C.occurs,d⟩
    obtain ⟨ys,o,det⟩ := key.transfer r s (.of_potential a _) (.of_potential a.symm _)
    exact ⟨p,⟨_,C.chart,ys,o⟩,det,g,f⟩
  · have key : HasKey (ξ := ξ) l (.inr K) := h.2
    have eq := le_antisymm ((levelLE_iff s r).mp (.of_potential a.symm _))
      ((levelLE_iff r s).mp (.of_potential a _))
    exact ⟨eq.trans h.1,key.transfer r s (.of_potential a _) (.of_potential a.symm _)⟩

theorem potential_iff_record (r : Receiver ξ l) (s : Receiver ξ k)
    (h : Records ξ l t) (g : Records ξ k t') :
    PotentialIso (L := chartLanguage) M N ↔ t = t' := by
  refine ⟨fun a => Records.unique s (h.transfer r s a) g,?_⟩
  rintro rfl
  obtain ⟨a,ha,ea⟩ := h.key
  obtain ⟨b,hb,eb⟩ := g.key
  exact potential_of_tag r s ha hb (ea.trans eb.symm)

theorem iso_iff_record [Countable M] [Countable N] (r : Receiver ξ l) (s : Receiver ξ k)
    (h : Records ξ l t) (g : Records ξ k t') :
    Nonempty (M ≃[chartLanguage] N) ↔ t = t' :=
  countable_potentialIso_iff_iso.symm.trans (potential_iff_record r s h g)

/-- Realize the nonuniform row (1,j) by joining two departures, then forgetting them. -/
theorem low_pair (ξ : Ordinal.{0}) (j : ℕ) (big : 1 < j) :
    ∃ P : Chart (Fin 2) ξ, P.topGrade = j ∧ ¬ P.Flat := by
  let d : ℕ+ := ⟨j,by omega⟩
  let X := Uniform.departing (Fin 1) 1 (Order.lt_succ ξ)
  let Y := Uniform.departing (Fin 1) d (Order.lt_succ ξ)
  obtain ⟨G,s⟩ := strip (Generic.empty_embeds X (emptyMap 1))
    (Generic.empty_embeds Y (Fin.castAddEmb 1)) False
  have gx : X.atGrade ξ = 1 := Uniform.grade 1 ⟨0,mem_startingMask.mpr le_rfl⟩
  have gy : Y.atGrade ξ = j := Uniform.grade d ⟨0,mem_startingMask.mpr le_rfl⟩
  have gg : G.atGrade ξ = j := (s.grade ξ).trans (by rw [gx,gy,max_eq_right big.le])
  let i := Fin.castAdd 1 (0 : Fin 1)
  have h : G.label i = some (ξ,1) := (s.left.label 0).symm
  have hx : i ∈ startingMask G.label ξ := mem_startingMask.mpr (by rw [h]; exact le_rfl)
  have one : (G.label i).offset ξ = 1 := by simp [h,Stamp.offset]
  have low : (G.label i).offset ξ < G.atGrade ξ := by rw [one,gg]; exact_mod_cast big
  have row := G.tables.low_forces_row (G.blocks ξ (Order.lt_succ ξ)) hx low i hx
  refine ⟨G.project ξ (Order.le_succ ξ),?_,?_⟩
  · unfold Chart.topGrade; rw [G.top_after_projection]; exact gg
  · unfold Flat Chart.topGrade
    rw [G.top_after_projection]
    intro flat
    rw [min_eq_left low.le,show G.tables.row _ i = _ from flat i hx] at row
    exact low.ne row

/-- Every admissible table entry occurs on the natural numbers, including at stage zero. -/
theorem realize_record (small : ξ < ω₁) (ok : Admissible ξ t) :
    ∃ (_ : chartLanguage.Structure ℕ) (p : ℕ → Stamp), Receiver ξ p ∧ Records ξ p t := by
  rcases t with ⟨j,b⟩|K
  · obtain ⟨pos,big⟩ := ok
    have seed : ∃ n, ∃ P : Chart (Fin n) ξ, P.topGrade = j ∧ (P.Flat ↔ b = true) := by
      cases b with
      | false =>
        obtain ⟨P,g,nf⟩ := low_pair ξ j (big rfl)
        exact ⟨_,P,g,by simp [nf]⟩
      | true =>
        let d : ℕ+ := ⟨j,pos⟩
        exact ⟨_,topPoint ξ d,topPoint_grade ξ d,iff_of_true (topPoint_flat ξ d) rfl⟩
    obtain ⟨n,P,g,f⟩ := seed
    obtain ⟨S,p,r,o,m⟩ := Generic.seed_copy small P (pos.trans_eq g.symm)
    exact ⟨S,p,r,pos,⟨_,P,_,o⟩,m,g,f⟩
  · let w : Level := ⟨ξ,small.trans (omega_lt_omega.mpr one_lt_two)⟩
    obtain ⟨S,h⟩ := countable_complete_at w small K ok
    let := h.structureOn
    exact ⟨h.structureOn,h.label,h.receiver,(Scott.sampleOfComplete h).grade,h.generic⟩

/-- Exact census with no choice of labels left implicit in the admissibility condition. -/
theorem census_iff (small : ξ < ω₁) (t : Tag) :
    Admissible ξ t ↔ ∃ (_ : chartLanguage.Structure ℕ) (p : ℕ → Stamp),
      Receiver ξ p ∧ ¬ Reaches ℕ (Order.succ ξ) ∧ Records ξ p t := by
  constructor
  · intro ok
    obtain ⟨S,p,r,h⟩ := realize_record small ok
    exact ⟨S,p,r,h.terminal r,h⟩
  · rintro ⟨_,_,r,_,h⟩
    exact h.admissible r

end VCSimpler.Reading
