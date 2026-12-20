module

public import VCSimpler.FO.ExceptionalStage
public import VCSimpler.FO.AuxiliarySmallBounds
public import VCSimpler.FO.WideComparePotential

/-! # Finite anchors for graphs without a marked path at cofinal thresholds

In the cofinal case the near levels form a finite initial segment. Otherwise
only the least upper bound of the thresholds, if present, needs to be named.
One further graph move forces that bound to be fixed.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language Ordinal TauCeti Auxiliary Auxiliary.LabelRead
open TriangleGraph.CutLift (Center)
open scoped Classical TriangleGraph

attribute [local instance] decoded centerDec

private theorem upper_of_type {M I : Type} [lang.Structure M] {a b : I → M}
    (o : OrderLaws M) (t : SameType a b) (j : I) (u : o.Upper (a j)) :
    o.Upper (b j) := by
  have above (i : ℕ) : Below (o.value i) (a j) := by
    rcases o.linear _ _ (o.value_mem i) u.1 with eq | lt | gt
    · exact (u.2 (i+1) (eq ▸ o.value_lt (Nat.lt_succ_self i))).elim
    · exact lt
    · exact (u.2 i gt).elim
  have high (i : ℕ) : Below (o.value i) (b j) :=
    (Smallness.realize_above o _ i).mp
      ((t.comp (fun _ : Unit => j) (Smallness.above i)).mp
        ((Smallness.realize_above o _ i).mpr (above i)))
  exact ⟨(o.typed _ _ (high 0)).2,fun i lt =>
    o.irrefl _ (o.trans _ _ _ (high i) lt)⟩

variable {V : Type} {G : SimpleGraph V}

/-- Play the original least upper bound on the right. If its named image
were larger, the reply on the left would be a strictly smaller upper bound. -/
private theorem fix_least_upper (o : OrderLaws (Center G))
    {n : ℕ} {a b : Fin n → Center G} (h : WideCompare.Depth 0 a b)
    (j : Fin n) (u : o.Upper (a j)) (least : ∀ y, o.Upper y → ¬ Below y (a j)) :
    b j = a j := by
  let := HubFormulas.model G
  unfold WideCompare.Depth at h
  rw [add_zero] at h
  have t : SameType a b := fun φ => decode_realize_iff_of_graph_bf (h.mono le_self_add) φ
  have v := upper_of_type o t j u
  rcases o.linear _ _ v.1 u.1 with eq | lt | gt
  · exact eq
  · exact (least _ v lt).elim
  obtain ⟨y,hy⟩ := exists_center_of_graph_bf (δ := 0) (a := b) (b := a)
    (by simpa using h.symm) (a j)
  rw [add_zero] at hy
  have same : SameType (Fin.snoc b (a j)) (Fin.snoc a y) :=
    fun φ => decode_realize_iff_of_graph_bf hy φ
  have uy : o.Upper y := by
    simpa only [Fin.snoc_last] using upper_of_type o same (Fin.last n)
      (by simpa only [Fin.snoc_last] using u)
  have rel : Below (a j) (b j) ↔ Below y (a j) := by
    simpa only [Formula.realize_rel₂,Term.realize_var,Fin.snoc_last,Fin.snoc_castSucc,Below]
      using same (ltSymbol.formula₂ (.var (Fin.last n)) (.var j.castSucc))
  exact (least y uy (rel.mp gt)).elim

variable [Countable V]

private theorem exceptional_anchors (A : Auxiliary.Laws (Center G))
    (miss : ¬ ∃ ξ, Auxiliary.GraphHeight G ξ) :
    ∃ (d : ℕ) (z : Fin d → Center G),
      (A.order.Cofinal → ∀ i, NearLevel (Center G) i → ∃ j, Near i (z j)) ∧
      (∀ x, A.order.Upper x → (∀ y, A.order.Upper y → ¬ Below y x) → ∃ j, z j = x) := by
  by_cases co : A.order.Cofinal
  · have fail : ¬ ∀ i, NearLevel (Center G) i := fun all =>
      miss ((hasHeight_iff A).mpr ⟨co,all⟩).exists
    obtain ⟨k,cut⟩ := (nearLevels_cases A.nodes A.marks).resolve_left fail
    obtain ⟨p,_,near⟩ := markedThrough_near A.nodes A.marks k
    refine ⟨k,fun i => p i,fun _ i hi => ?_,fun x upper _ => ?_⟩
    · exact ⟨⟨i,(cut i).mp hi⟩,near i ((cut i).mp hi).le hi⟩
    · exact ((A.order.cofinal_iff_no_upper_bound.mp co) ⟨x,upper⟩).elim
  by_cases has : A.order.HasLeastUpper
  · obtain ⟨x,u,least⟩ := has
    refine ⟨1,fun _ => x,fun h => (co h).elim,fun y v first => ⟨0,?_⟩⟩
    exact (A.order.linear x y u.1 v.1).resolve_right
      (not_or.mpr ⟨first x u,least y v⟩)
  exact ⟨0,Fin.elim0,fun h => (co h).elim,fun x u least => (has ⟨x,u,least⟩).elim⟩

/-- Apply the exceptional orbit criterion after appending a fixed finite
tuple of centers, chosen independently of the graph tuple being tested. -/
theorem processRank_lt_of_no_path
    (sat : letI := HubFormulas.model G; V ⊨ Auxiliary.graphTheory)
    (miss : ¬ ∃ ξ, Auxiliary.GraphHeight G ξ)
    (A : Auxiliary.Laws (Center G) := (Auxiliary.model_iff _).mp
      (TriangleGraph.decode_model Auxiliary.theory G sat).1) :
    processRank G < ω + ω := by
  obtain ⟨d,z,near,upper⟩ := exceptional_anchors A miss
  have small : ω + (1 + (d : Ordinal.{0})) < ω + ω :=
    add_lt_add_right (by simpa using natCast_lt_omega0 (1 + d)) ω
  refine lt_of_le_of_lt ?_ small
  let := HubFormulas.model G
  rw [processRank,selfStabilizationOrdinal_eq_iSup_orbitRank]
  apply Ordinal.iSup_le
  rintro ⟨n,x⟩
  obtain ⟨a,ha⟩ := exists_owners (TriangleGraph.decode_model Auxiliary.theory G sat).2.laws x
  apply graph_orbitRank_le_of_owner_match sat x a ha
  intro b h
  have depth : WideCompare.Depth (0 + (d : Ordinal.{0})) a b := by
    simpa only [WideCompare.Depth,zero_add,add_assoc] using h
  obtain ⟨w,hw⟩ := WideCompare.Depth.append (ξ := 0) depth z
  have t : SameType (Fin.append a z) (Fin.append b w) := by
    unfold WideCompare.Depth at hw
    rw [add_zero] at hw
    exact fun φ => decode_realize_iff_of_graph_bf (hw.mono le_self_add) φ
  have nodes : A.order.Cofinal → ∀ i, NearLevel (Center G) i →
      ∃ j, Near i (Fin.append a z j) := by
    intro co i hi
    obtain ⟨j,hj⟩ := near co i hi
    exact ⟨Fin.natAdd n j,by rwa [Fin.append_right]⟩
  have fixed : ∀ x, A.order.Upper x → (∀ y, A.order.Upper y → ¬ Below y x) →
      ∃ j, Fin.append a z j = x ∧ Fin.append b w j = x := by
    intro y u least
    obtain ⟨j,hj⟩ := upper y u least
    have eq : Fin.append a z (Fin.natAdd n j) = y := by rwa [Fin.append_right]
    refine ⟨_,eq,(fix_least_upper A.order hw _ ?_ ?_).trans eq⟩
    · rwa [eq]
    · rwa [eq]
  obtain ⟨e,he⟩ := PrimeEmbedding.anchored_orbit A t nodes fixed
  refine ⟨e,funext fun i => ?_⟩
  simpa only [Function.comp_apply,Fin.append_left] using he (Fin.castAdd d i)

end VCSimpler.FO.TriangleGraph.Wide
