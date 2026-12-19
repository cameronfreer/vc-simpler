module

public import VCSimpler.FO.FaceWeightCharge
public import VCSimpler.FO.AuxiliaryRowTyping

/-! # Heavy weights above all mixed output contributions

For an outside vertex x take a strict upper bound on the weights on
the union of the requested outputs with the finite set charged to x.
A pair internal to an old output is light by the diagonal row.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.FaceWeight

open FirstOrder

variable {M : Type} [lang.Structure M] {n : ℕ} [NeZero n]
  {o : OrderLaws M} {P Z Y : Set M} {w : M → M} {z : M}

private theorem finite_bound (o : OrderLaws M) (W : WeightLaws M) (n : ℕ)
    {S : Set M} (fin : S.Finite) :
    ∃ t, Below (o.value (n+1)) t ∧ ∀ v ∈ weightValues n S, Below v t := by
  obtain ⟨u,hu,_⟩ := W.setWeight_existsUnique o n fin
  have ord (v) (hv : v ∈ weightValues n S) : InOrder v := by
    rcases hv with low | ⟨x,_,y,_,h⟩
    · exact o.threshold_mem _ _ low
    · exact (W.typed _ _ _ _ h).2.2.2
  have ex : ∃ t, Below (o.value (n+1)) t ∧ Below u t := by
    rcases o.linear _ _ (ord u hu.1) (o.value_mem (n+1)) with rfl | lt | gt
    · obtain ⟨t,h⟩ := o.noMax _ (o.value_mem (n+1))
      exact ⟨t,h,h⟩
    · obtain ⟨t,h⟩ := o.noMax _ (o.value_mem (n+1))
      exact ⟨t,h,o.trans _ _ _ lt h⟩
    · obtain ⟨t,h⟩ := o.noMax _ (ord u hu.1)
      exact ⟨t,o.trans _ _ _ gt h,h⟩
  obtain ⟨t,ht,ut⟩ := ex
  refine ⟨t,ht,fun v hv => ?_⟩
  rcases o.linear _ _ (ord v hv) (ord u hu.1) with rfl | vu | uv
  · exact ut
  · exact o.trans _ _ _ vu ut
  · exact (hu.2 _ hv uv).elim

/-- The target of a defined transfer is light, using only local laws. -/
theorem output_light (o : OrderLaws M) (W : WeightLaws M) (typing : RowTyping M)
    (maps : MapLaws n M) {b r} (d : DefinedTransfer n z b r) :
    LightSet n (Set.range r) := by
  have row := typing (n+1) (fun _ => r) _ _ (((maps.defined_iff o).mp d).2.1)
  rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ v hv
  have low := row.light _ (o.threshold_value 0) 0 j 0 k (W.typed _ _ _ _ hv).2.2.1
  exact (o.threshold_iff 0 v).mpr (W.unique _ _ _ _ _ hv low)

/-- P is the finite base, Z the specified nodes, Y the specified output
vertices. The order value w x is assigned to the pair of the fresh vertex
with x. The charged vertex may depend on the output contribution. -/
structure Bounds (o : OrderLaws M) (n : ℕ) [NeZero n] (P Z Y : Set M) (w : M → M) : Prop where
  high : ∀ x, Below (o.value (n+1)) (w x)
  pay : ∀ z ∈ Z, ∀ b r, DefinedTransfer n z b r → ¬ Set.range b ⊆ P →
    ∀ v ∈ weightValues n (Y ∪ Set.range r), ∃ x ∈ Set.range b, x ∉ P ∧ Below v (w x)

/-- No single bound on all the old outputs is required. -/
theorem exists_bounds (o : OrderLaws M) (W : WeightLaws M) (typing : RowTyping M)
    (maps : MapLaws n M) (fp : P.Finite) (fz : Z.Finite) (fy : Y.Finite)
    (charges : ∀ z ∈ Z, Chargeable n z) : ∃ w, Bounds o n P Z Y w := by
  obtain ⟨K,fk,hit⟩ := outside_cover fz fp charges
  choose w high bound using fun x => finite_bound o W n (fy.union (fk x))
  refine ⟨w,high,?_⟩
  intro z hz b r d out v hv
  have low (t : Threshold 0 v) : ∃ x ∈ Set.range b, x ∉ P ∧ Below v (w x) := by
    obtain ⟨x,hx,hp⟩ := Set.not_subset.mp out
    exact ⟨x,hx,hp,bound x v (.inl t)⟩
  rcases hv with t | ⟨a,ha,c,hc,wt⟩
  · exact low t
  rcases ha with ha | ha <;> rcases hc with hc | hc
  · obtain ⟨x,hx,hp⟩ := Set.not_subset.mp out
    exact ⟨x,hx,hp,bound x v (.inr ⟨a,.inl ha,c,.inl hc,wt⟩)⟩
  · obtain ⟨x,hx,hp,k⟩ := hit z hz b r d out c hc
    exact ⟨x,hx,hp,bound x v (.inr ⟨a,.inl ha,c,.inr k,wt⟩)⟩
  · obtain ⟨x,hx,hp,k⟩ := hit z hz b r d out a ha
    exact ⟨x,hx,hp,bound x v (.inr ⟨a,.inr k,c,.inl hc,wt⟩)⟩
  · exact low (output_light o W typing maps d a ha c hc v wt)

/-- Strict domination of the output maximum by a single charged input.
This form applies before installing the new mixed weights. -/
theorem Bounds.dominates (H : Bounds o n P Z Y w) (hz : z ∈ Z) {b r}
    (d : DefinedTransfer n z b r) (out : ¬ Set.range b ⊆ P)
    {S : Set M} (sub : S ⊆ Y) {v : M} (dst : SetWeight n (S ∪ Set.range r) v) :
    ∃ x ∈ Set.range b, x ∉ P ∧ Below v (w x) := by
  apply H.pay z hz b r d out v
  rcases dst.1 with t | ⟨a,ha,c,hc,wt⟩
  · exact .inl t
  · have inc : S ∪ Set.range r ⊆ Y ∪ Set.range r := Set.union_subset_union sub Set.Subset.rfl
    exact .inr ⟨a,inc ha,c,inc hc,wt⟩

/-- The mixed S4 inequality when the chosen weights are present. -/
theorem Bounds.mixed (H : Bounds o n P Z Y w) (hz : z ∈ Z) {b r}
    (d : DefinedTransfer n z b r) (out : ¬ Set.range b ⊆ P)
    {S T : Set M} (sub : T ⊆ Y) {y u v : M} (hy : y ∈ S)
    (mixed : ∀ x ∈ Set.range b, x ∉ P → Weight (n-1) y x (w x))
    (src : SetWeight (n-1) (S ∪ Set.range b) u)
    (dst : SetWeight n (T ∪ Set.range r) v) : ¬ Below u v := by
  obtain ⟨x,hx,hp,lt⟩ := H.dominates hz d out sub dst
  exact fun uv => src.2 _ (.inr ⟨y,.inl hy,x,.inr hx,mixed _ hx hp⟩) (o.trans _ _ _ uv lt)

/-- Specialize to a single finite request, including all its order entries,
nodes and target vertices in P. -/
theorem Births.bounds {path : M} {original : Set M} {I : Type}
    (b : Births n path original) (tags : Tags n path original I)
    (o : OrderLaws M) (W : WeightLaws M) (typing : RowTyping M)
    (maps : MapLaws n M) (fp : P.Finite) : ∃ w, Bounds o n P P P w :=
  exists_bounds o W typing maps fp fp fp (fun z _ => b.chargeable tags maps z)

end VCSimpler.FO.Auxiliary.FaceWeight
