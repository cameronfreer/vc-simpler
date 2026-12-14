module

public import VCSimpler.GenericReceiver
public import VCSimpler.BoundedLists
public import VCSimpler.Mutual

/-! # Necessity of the single determination bit at each positive flat root -/

@[expose] public section

namespace VCSimpler.Generic

open Chart Reading Ordinal

variable {ξ : Ordinal.{0}} {n : ℕ}

/-- The initial segment carrying A is still closed and the current chart
is minimal over it. -/
def Keeps (A : Chart (Fin n) ξ) (P : Node ξ) :=
  ∃ h : n ≤ P.size, A.Embeds P.chart (Fin.castLEEmb h) ∧ P.chart.Fixed (Fin.castLEEmb h)

/-- A positive chart admits a proper minimal extension, even when its top row
has a low. In that case the projection of the extended block forces minimality. -/
theorem grow_seed (C : Chart (Fin n) ξ) (pos : 0 < C.topGrade) :
    ∃ G : Chart (Fin (n+1)) ξ, C.Embeds G (Fin.castAddEmb 1) ∧ G.Fixed (Fin.castAddEmb 1) := by
  let d : ℕ+ := ⟨_,pos⟩
  by_cases flat : C.Flat
  · obtain ⟨G,s⟩ := strip (empty_embeds C (emptyMap _))
      (empty_embeds (topPoint ξ d) (Fin.castAddEmb 1)) True
    exact ⟨G,s.left,s.left_min (.inr ⟨trivial,(topPoint_grade ξ d).le,
      fun f => pos.ne' ((fixed_empty_iff _ _).mp f),flat⟩)⟩
  obtain ⟨F,hf,gf,x,hx,low⟩ := with_low flat
  let Y := Uniform.departing (Fin 1) d (Order.lt_succ ξ)
  obtain ⟨G,s⟩ := strip (empty_embeds F (emptyMap _))
    (empty_embeds Y (Fin.castAddEmb 1)) False
  have gy : Y.atGrade ξ = C.topGrade := Uniform.grade d ⟨0,mem_startingMask.mpr le_rfl⟩
  have gg := (s.grade ξ).trans (max_eq_left (gy.trans gf.symm).le)
  refine ⟨G.project ξ (Order.le_succ ξ),hf ▸ s.left.project_embeds (Order.le_succ ξ),?_⟩
  unfold Fixed
  rw [G.top_after_projection]
  exact s.left.minimal_start_of_low gg hx low

theorem seed_chain (hξ : ξ < ω₁) (A : Chart (Fin n) ξ)
    (pos : 0 < A.topGrade) : ∃ T : Chain ξ True, ∀ i, Keeps A (T.node i) := by
  have base : Keeps A ⟨n,A⟩ :=
    ⟨le_rfl,(Prefix.refl ⟨n,A⟩).embeds,A.fixed_onto _⟩
  refine schedule hξ True (Keeps A) ⟨_,base⟩ ?_
  rintro P q ⟨h,e,m⟩
  have keep {G : Chart (Fin (P.size+1)) ξ} (g : P.chart.Embeds G (Fin.castAddEmb 1))
      (f : G.Fixed (Fin.castAddEmb 1)) : Keeps A ⟨_,G⟩ :=
    ⟨h.trans (Nat.le_succ _),e.comp g, (g.fixed_comp (e := Fin.castLEEmb h)).mpr ⟨f,m⟩⟩
  by_cases ready : q.Ready P ∧ q.2.1.Fixed (Fin.castAddEmb 1)
  · obtain ⟨⟨B,f,hB,hD,eq⟩,fixed⟩ := ready
    obtain ⟨G,s⟩ := strip hB hD False
    exact ⟨⟨_,G⟩,keep s.left (s.left_min (.inl fixed)),⟨Nat.le_succ _,s.left⟩,Nat.lt_succ_self _,
      fun _ _ => ⟨donorInclusion f 1,s.right,fun i => by rw [donor_left]; exact eq i⟩⟩
  obtain ⟨G,g,fixed⟩ := grow_seed P.chart (pos.trans_eq (e.fixed_grade m))
  exact ⟨⟨_,G⟩,keep g fixed,⟨Nat.le_succ _,g⟩,Nat.lt_succ_self _,
    fun r f => (ready ⟨r,f trivial⟩).elim⟩

theorem protected_chain (hξ : ξ < ω₁) (A : Chart (Fin n) ξ) (_flat : A.Flat)
    (pos : 0 < A.topGrade) : ∃ T : Chain ξ True, ∀ i, Keeps A (T.node i) :=
  seed_chain hξ A pos

open Reading.Context

/-- A chart of positive top grade can be made determining on ℕ. -/
theorem seed_copy (hξ : ξ < ω₁) (A : Chart (Fin n) ξ)
    (pos : 0 < A.topGrade) :
    ∃ (_ : chartLanguage.Structure ℕ) (l : ℕ → Stamp), Receiver ξ l ∧
      Occurs l A Fin.val ∧ Determines l (Set.range (Fin.val (n := n))) ξ := by
  obtain ⟨T,hT⟩ := seed_chain hξ A pos
  let := T.structureOn
  obtain ⟨le,e,_⟩ := hT 0
  have o : Occurs T.label A Fin.val :=
    ⟨(T.names_at 0 _ (Fin.castLEEmb le)).mpr e.fits,
      fun i => (T.label_at 0 (Fin.castLE le i)).trans (e.label i).symm⟩
  refine ⟨T.structureOn,T.label,T.receiver,o,?_⟩
  intro k D xs occ sub
  let P : Context ξ T.label := ⟨n,A,Fin.val,o⟩
  let B : Context ξ T.label := ⟨k,D,xs,occ⟩
  obtain ⟨j,f,hf,hs⟩ := occ.1
  let C : Context ξ T.label := ⟨_,T.stageChart j,Fin.val,
    (T.names_at j _ id).mpr (by simpa using! (Prefix.refl (T.node j)).embeds.fits),
    T.label_at j⟩
  have bc : B ≤ C := by rintro _ ⟨i,rfl⟩; exact ⟨f i,hs i⟩
  apply ((minimal_factor T.lawful (show P ≤ B from sub) bc).mp ?_).2
  obtain ⟨h,_,m⟩ := hT j
  have eq : indices C.point (Set.range P.point) = carrier (Fin.castLEEmb h) := by
    ext i
    rw [mem_indices,carrier,Finset.mem_map]
    exact ⟨fun ⟨z,hz⟩ => ⟨z,Finset.mem_univ _,Fin.ext hz⟩,fun ⟨z,_,hz⟩ => ⟨z,congrArg Fin.val hz⟩⟩
  unfold Context.Minimal
  rw [eq]
  exact m

/-- A flat chart of positive top grade can be made determining on ℕ. -/
theorem determining_copy (hξ : ξ < ω₁) (A : Chart (Fin n) ξ) (_flat : A.Flat)
    (pos : 0 < A.topGrade) :
    ∃ (_ : chartLanguage.Structure ℕ) (l : ℕ → Stamp), Receiver ξ l ∧
      Occurs l A Fin.val ∧ Determines l (Set.range (Fin.val (n := n))) ξ :=
  seed_copy hξ A pos

/-- At a positive flat root the extra bit really can vary. The two
realizations agree even on the uncapped grade bound and all root offsets. -/
theorem flat_bit_sharp (hξ : ξ < ω₁) (A : Chart (Fin n) ξ) (flat : A.Flat)
    (pos : 0 < A.topGrade) (want : Prop) :
    ∃ (_ : chartLanguage.Structure ℕ) (l : ℕ → Stamp), Receiver ξ l ∧
      Occurs l A Fin.val ∧ gradeBound ξ l = ↑A.topGrade ∧
      (∀ i ∈ finalTop A.label, limiting ξ l i.val = ↑A.topGrade) ∧
      (Determines l (Set.range (Fin.val (n := n))) ξ ↔ want) := by
  have realize : ∃ (_ : chartLanguage.Structure ℕ) (l : ℕ → Stamp), Receiver ξ l ∧
      Occurs l A Fin.val ∧ gradeBound ξ l = ↑A.topGrade ∧
      (Determines l (Set.range (Fin.val (n := n))) ξ ↔ want) := by
    by_cases b : want
    · obtain ⟨S,l,r,o,m⟩ := determining_copy hξ A flat pos
      exact ⟨S,l,r,o,determining_grade r.1 ⟨n,A,_,o⟩ m,iff_of_true m b⟩
    obtain ⟨E,h,_,eq,u,nm⟩ := uniform_extension A ⟨A.topGrade,pos⟩ le_rfl
    change E.topGrade = A.topGrade at eq
    obtain ⟨S,l,r,o,m⟩ := determining_copy hξ E u (pos.trans_eq eq.symm)
    have oa : Occurs l A Fin.val := o.pull r.1 h
    have no : ¬ Determines l (Set.range (Fin.val (n := n))) ξ := by
      have copy : ∃ ys : Fin 1 → ℕ, Occurs l E (Fin.append Fin.val ys) := by
        exact ⟨Fin.val ∘ Fin.natAdd n, (congrArg (Occurs l E)
          (Fin.append_castAdd_natAdd (m := n) (n := 1) (f := Fin.val))).mpr o⟩
      exact fun det => nm ((r.tests h oa copy).2.2 det)
    exact ⟨S,l,r,oa,(determining_grade r.1 ⟨_,E,_,o⟩ m).trans (congrArg Nat.cast eq),
      iff_of_false no b⟩
  obtain ⟨S,l,r,o,g,b⟩ := realize
  refine ⟨S,l,r,o,g,fun i hi => ?_,b⟩
  refine le_antisymm ((limiting_le r.1 ((o.2 i).trans (mem_finalTop.mp hi))).trans_eq g) ?_
  let C : Context ξ l := ⟨_,A,_,o⟩
  exact (congrArg Nat.cast (flat i hi).symm).le.trans ((C.limiting_lawful r.1).row_le hi)

/-- The spectrum has no gaps in height. The determining singleton bounds
the top grade by one, so even the next stage is impossible. -/
theorem exact_height (hξ : ξ < ω₁) :
    ∃ (_ : chartLanguage.Structure ℕ), FirstOrder.Language.SentenceInf.Realize Coding.sentence ℕ ∧
      Reaches ℕ ξ ∧ ¬ Reaches ℕ (Order.succ ξ) := by
  obtain ⟨S,l,r,o,m⟩ := determining_copy hξ (topPoint ξ 1) (topPoint_flat ξ 1)
    (by rw [topPoint_grade]; exact Nat.zero_lt_one)
  refine ⟨S,?_,⟨l,r⟩,?_⟩
  · apply receiver_zero_iff.mp
    have p := receiver_project r (show 0 ≤ ξ from bot_le)
    have zero : (fun x => (l x).project 0) = fun _ => none := by
      funext x
      rcases l x with _ | ⟨β,d⟩ <;> simp [Stamp.project]
    exact zero ▸ p
  rintro ⟨q,v⟩
  have b := successor_unbounded v (congrFun (receiver_unique (receiver_project v (Order.le_succ ξ)) r))
  let A : Context ξ l := ⟨_,_,_,o⟩
  exact (ENat.natCast_lt_top A.topGrade).ne ((determining_grade r.1 A m).symm.trans b)

end VCSimpler.Generic
