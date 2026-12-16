module

public import VCSimpler.RootedHistory
public import VCSimpler.MaximalRanks

/-! # Every realized Scott process has maximally many rigid realizations

At its last stage a model either has a finite determining chart, or
satisfies the full extension property up to a grade bound. We build the
same kind of model in each case, prescribing the attachment of fresh
neighbors at cofinally many stages. Those choices distinguish subsets of
ω₁, without changing the sets of realized back-and-forth types.
-/

@[expose] public section

namespace VCSimpler.Scott

open TauCeti Ordinal Cardinal UncountableModel Reading Reading.Context

universe u

variable {X : Type}

private theorem maximal_for_key (hX : #X = ℵ₁) (M : Model.{u})
    (P : chartLanguage.Structure X → Prop) (includeRigid : ∀ s, RigidInClass M s → P s)
    (w : Height) {l : M.carrier → Stamp} (r : Receiver w.ξ l)
    (need : Prop) (F : Chart (Fin 1) w.ξ) (root : Context w.ξ l) (pos : 0 < root.size)
    (fixed : need → Determines l (Set.range root.point) w.ξ)
    (gen : ¬ need → ExactAbove l ∅ (boundedClass w.ξ (gradeBound w.ξ l)))
    (small : F.topGrade ≤ gradeBound w.ξ l) : #(IsoClasses P) = 2 ^ ℵ₁ := by
  have : Infinite X := infinite_iff.mpr (aleph0_lt_aleph_one.le.trans_eq hX.symm)
  obtain ⟨d⟩ := Cardinal.eq.mp (show #first.ToType = #X by simp [hX,first])
  let e := (Ordinal.ToType.mk (o := first)).toEquiv.trans d
  obtain ⟨H,U,key,sep⟩ := Tower.coded_above w e need F small root.chart pos root.grade_le_bound
  refine mk_isoClasses_eq hX P (fun s => (U s).structureOn) (fun s => includeRigid _ ?_)
    (fun s t ⟨f⟩ => (sep s t f).1)
  let := (U s).structureOn
  have sat : ModelsSentence (U s).structureOn := by
    have b := receiver_project (U s).receiver (show 0 ≤ w.ξ from bot_le)
    have zero : (fun x => ((U s).label x).project 0) = fun _ => none := by
      funext x
      cases (U s).label x with
      | none => rfl
      | some p => rcases p with ⟨β,d⟩; simp [Stamp.project]
    exact receiver_zero_iff.mp (zero ▸ b)
  refine ⟨⟨sat,?_⟩,fun f => (sep s s f).2⟩
  by_cases h : need
  · exact potential_of_tag (U s).receiver r (key h s)
      (t := .inl ⟨root.size,root.chart⟩) ⟨root.point,root.occurs,fixed h⟩ rfl
  · have full : Complete (H s).family := (eq_false h) ▸ U s
    exact potential_of_exact_empty full.lawful r.1 full.generic (gen h)

private theorem maximal_including_rigid (hX : #X = ℵ₁) (M : Model.{u})
    (P : chartLanguage.Structure X → Prop) (includeRigid : ∀ s, RigidInClass M s → P s) :
    #(IsoClasses P) = 2 ^ ℵ₁ := by
  obtain ⟨ξ,lt,⟨l,r⟩,stop⟩ := M.base.last_any
  let w : Height := ⟨ξ,lt⟩
  have := r.1.infinite
  obtain ⟨x⟩ := (inferInstance : Nonempty M.carrier)
  obtain ⟨F,occ⟩ := singleton_occurs r.1 x
  let A : Context ξ l := ⟨1,F,_,occ⟩
  by_cases has : ∃ B : Context ξ l, Determines l (Set.range B.point) ξ
  · obtain ⟨B,det⟩ := has
    let := directed r.1
    obtain ⟨C,a,b⟩ := exists_ge_ge A B
    obtain ⟨i,_⟩ := a (show x ∈ Set.range A.point from ⟨(0 : Fin 1),rfl⟩)
    exact maximal_for_key hX M P includeRigid w r True F C (Nat.zero_lt_of_lt i.isLt)
      (fun _ => det.larger b) (fun h => (h trivial).elim) A.grade_le_bound
  push Not at has
  exact maximal_for_key hX M P includeRigid w r False F A (Nat.zero_lt_succ _)
    False.elim (fun _ => terminal_exact r stop has) A.grade_le_bound

/-- Every Scott class of the infinitary sentence contains the maximum
possible number of nonisomorphic rigid models in cardinality ℵ₁. -/
theorem maximal_rigid_every_class (hX : #X = ℵ₁) (M : Model.{u}) :
    #(IsoClasses (RigidInClass (X := X) M)) = 2 ^ ℵ₁ :=
  maximal_including_rigid hX M _ (fun _ h => h)

/-- The same count without the rigidity restriction. -/
theorem maximal_every_class (hX : #X = ℵ₁) (M : Model.{u}) :
    #(IsoClasses (InScottClass (X := X) M)) = 2 ^ ℵ₁ :=
  maximal_including_rigid hX M _ (fun _ h => h.1)

end VCSimpler.Scott
