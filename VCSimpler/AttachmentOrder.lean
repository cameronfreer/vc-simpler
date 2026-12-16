module

public import VCSimpler.OrdinalTower
public import VCSimpler.TailIdentity

/-! # Isomorphisms preserve late positions in one-point towers -/

@[expose] public section

namespace VCSimpler.UncountableModel.Tower.History

open Set Coding FirstOrder

variable {w : Height} {X : Type} {K : ℕ∞} {e : Index ≃ X}

theorem pair (H : History w e K) {i j : Index} (le : i ≤ j) :
    ∃ R ∈ H.stage j, e i ∈ range R.pt ∧ e j ∈ range R.pt := by
  obtain ⟨A,ha,ai⟩ := (H.step i).cover
  obtain ⟨B,hb,bj⟩ := (H.step j).cover
  obtain ⟨R,hr,a,b⟩ := (H.step j).good.dir _ (H.mono le ha) _ hb
  exact ⟨R,hr,Node.range_le a ai,Node.range_le b bj⟩

theorem fresh (H : History w e K) (j : Index) :
    ∀ R ∈ prior j (fun i _ => H.stage i), e j ∉ range R.pt := by
  rintro R (rfl | h) m
  · obtain ⟨k,_⟩ := m
    exact Fin.elim0 k
  obtain ⟨i,h⟩ := mem_iUnion.mp h
  exact (show i.val < j from i.property).not_ge (H.bound _ R h j m)

variable {need : Prop} [Infinite X] {H J : History w e K}

/-- If i precedes j, then outside a finite set of exceptions, every older
point together with j forces i into any closed chart containing them. -/
theorem earlier (U : Complete H.family need) {i j : Index} (lt : i < j) :
    ∃ s : Set X, s.Finite ∧ ∀ k, k < j → e k ∉ s →
      ∀ {n} {a : BaseChart n} {xs}, @Names X U.structureOn n a xs →
      e j ∈ range xs → e k ∈ range xs → e i ∈ range xs := by
  obtain ⟨R,hr,ri,rj⟩ := H.pair lt.le
  refine ⟨range R.pt,finite_range _,?_⟩
  intro k kj kr n a xs hn y t
  obtain ⟨D,hd,dk,_⟩ := H.pair kj.le
  obtain ⟨B,hb,rb,db⟩ := (H.step j).good.dir _ hr _ hd
  rcases (H.step j).form B hb with old | ⟨A,_,E,rfl⟩
  · exact (H.fresh j _ old (Node.range_le rb rj)).elim
  exact U.forces E (mem_iUnion.mpr ⟨j,hb⟩) (mem_iUnion.mpr ⟨j,hr⟩)
    rj ri kr (Node.range_le db dk) (Node.range_le rb ri) hn y t

/-- An isomorphism must eventually preserve order. Use a countable infinite
set of points lying below the compared positions in both enumerations. -/
theorem tail_mono (U : Complete H.family need) (V : Complete J.family need)
    (f : @Language.Equiv chartLanguage X X U.structureOn V.structureOn) :
    ∃ a : Index, StrictMonoOn (fun i => e.symm (f (e i))) (Ici a) := by
  let g := @Language.Equiv.toEquiv chartLanguage X X U.structureOn V.structureOn f
  let p := (e.trans g).trans e.symm
  have eq (i) : e (p i) = g (e i) := e.apply_symm_apply _
  let r := Infinite.natEmbedding X
  obtain ⟨b,hb⟩ := bounded_countable (range (p ∘ e.symm ∘ r)) (countable_range _)
  obtain ⟨a,ha⟩ := bounded_countable _
    ((countable_range (e.symm ∘ r)).union ((countable_Iio_index b).preimage p.injective))
  refine ⟨a,?_⟩
  intro i hi j hj lt
  change p i < p j
  by_contra! ge
  have ji := ge.lt_of_ne (fun h => lt.ne (p.injective h.symm))
  obtain ⟨s,hs,forced⟩ := earlier U lt
  obtain ⟨_,⟨m,rfl⟩,hm⟩ := (infinite_range_of_injective r.injective).exists_notMem_finite hs
  let k := e.symm (r m)
  have kj : k < j := lt_of_lt_of_le (ha _ (.inl ⟨m,rfl⟩)) hj
  have bj : b ≤ p j := le_of_not_gt fun h => (ha j (.inr h)).not_ge hj
  have pk : p k < p j := lt_of_lt_of_le (hb _ ⟨m,rfl⟩) bj
  obtain ⟨B,hB,bk,bj'⟩ := J.pair pk.le
  have named := V.names_node (mem_iUnion.mpr ⟨p j,hB⟩)
  have back : @Names X U.structureOn _ B.c.base (g.symm ∘ B.pt) :=
    (@Language.Equiv.map_rel chartLanguage X X V.structureOn U.structureOn
      (@Language.Equiv.symm chartLanguage X X U.structureOn V.structureOn f) _ B.c.base B.pt).mpr named
  have lift (z) (h : e (p z) ∈ range B.pt) : e z ∈ range (g.symm ∘ B.pt) := by
    obtain ⟨q,hq⟩ := h
    exact ⟨q,by simp [hq,eq]⟩
  have out : e k ∉ s := by simpa [k] using hm
  obtain ⟨q,hq⟩ := forced k kj out back (lift j bj') (lift k bk)
  apply ji.not_ge
  apply J.bound _ _ hB
  exact ⟨q,by rw [eq, ← hq]; simp⟩

/-- The underlying permutation fixes a final segment pointwise. -/
theorem tail_fixed (U : Complete H.family need) (V : Complete J.family need)
    (f : @Language.Equiv chartLanguage X X U.structureOn V.structureOn) :
    ∃ a : Index, ∀ i, a ≤ i → f (e i) = e i := by
  let g := @Language.Equiv.toEquiv chartLanguage X X U.structureOn V.structureOn f
  let back := @Language.Equiv.symm chartLanguage X X U.structureOn V.structureOn f
  obtain ⟨a,h⟩ := eventually_identity ((e.trans g).trans e.symm)
    (tail_mono U V f) (tail_mono V U back)
  refine ⟨a,fun i hi => e.symm.injective ?_⟩
  rw [e.symm_apply_apply]
  exact h i hi

end VCSimpler.UncountableModel.Tower.History
