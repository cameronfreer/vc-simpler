module

public import VCSimpler.FO.AuxiliaryPrimeEffectiveFinite
public import VCSimpler.FO.AuxiliaryWeakLimit
import Mathlib.Logic.Equiv.Fintype

/-! # Realizing finite requests over a tuple with an orbit witness -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeEffective

open EffectiveAge AgeProof

variable {p q r : Code} {G : SimpleGraph ℕ}

/-- Copies of q agree up to automorphism on the first p.1 vertices.
The witness also gives strict growth of the finite construction. -/
def Witness (G : SimpleGraph ℕ) (p q : Code) : Prop :=
  Initial p q ∧ p.1 < q.1 ∧ Valid q ∧
    ∀ f g : graph q ↪g G, ∃ σ : G ≃g G, ∀ i, i.val < p.1 → σ (f i) = g i

/-- A sufficient effective input is an enumerable subfamily, with at
least one certified witness above each member of the age. -/
def Supply (G : SimpleGraph ℕ) : Prop :=
  ∃ W : Code × Code → Prop, REPred W ∧
    (∀ p, Valid p → ∃ q, W (p,q)) ∧
    ∀ p q, Valid p → W (p,q) → Witness G p q

theorem Supply.selector (s : Supply G) (age : ComputablePred Valid) :
    ∃ w : Code → Code, Computable w ∧ ∀ p, Valid p → Witness G p (w p) := by
  obtain ⟨W,re,dense,sound⟩ := s
  have tot (p : Code) : ∃ q, ¬ Valid p ∨ W (p,q) := by
    by_cases h : Valid p
    · exact (dense p h).imp fun _ v => .inr v
    exact ⟨p,.inl h⟩
  obtain ⟨w,c,hw⟩ := select (((preimage age .fst).not.to_re).or re) tot
  exact ⟨w,c,fun p hp => sound p _ hp ((hw p).resolve_left (not_not.mpr hp))⟩

/-- Label a finite induced subgraph with a specified copy first. -/
theorem label (f : graph p ↪g G) {B : Set ℕ} (fin : B.Finite) (sub : Set.range f ⊆ B) :
    ∃ q, ∃ h : Initial p q, ∃ g : graph q ↪g G,
      (∀ i, g (h.emb i) = f i) ∧ Set.range g = B := by
  classical
  let _ := fin.fintype
  let t := Fintype.equivFin B
  let a : Fin p.1 ↪ B := ⟨fun i => ⟨f i,sub (Set.mem_range_self i)⟩,
    fun _ _ e => f.injective (congrArg Subtype.val e)⟩
  let d := a.trans t.toEmbedding
  have le : p.1 ≤ Fintype.card B := by simpa using Fintype.card_le_of_embedding d
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair (Fin.castLEEmb le) d
    (Fin.castLEEmb le).injective d.injective
  let v := e.trans t.symm
  let u := v.toEmbedding.trans (Function.Embedding.subtype (· ∈ B))
  have old (i) : u (Fin.castLE le i) = f i := by
    change (t.symm (e (Fin.castLE le i))).val = f i
    rw [show e (Fin.castLE le i) = t (a i) from he i, t.symm_apply_apply]
    rfl
  let H := G.comap u
  let q : Code := (Fintype.card B,mask H)
  let g : graph q ↪g G := ⟨u,by
    intro i j
    change G.Adj (u i) (u j) ↔ (graph (Fintype.card B,mask H)).Adj i j
    rw [graph_mask]; rfl⟩
  let k : graph p ↪g graph q := ⟨Fin.castLEEmb le,by
    intro i j
    rw [← g.map_rel_iff]
    change G.Adj (u (Fin.castLE le i)) (u (Fin.castLE le j)) ↔ _
    rw [old,old,f.map_rel_iff]⟩
  refine ⟨q,initial_of_emb k (fun _ => rfl),g,old,?_⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact (v i).property
  · intro hx
    exact ⟨v.symm ⟨x,hx⟩,congrArg Subtype.val (v.apply_symm_apply _)⟩

theorem factor {X : Type} {H : SimpleGraph X} (u : H ↪g G) (v : graph q ↪g G)
    (sub : Set.range u ⊆ Set.range v) :
    ∃ e : H ↪g graph q, ∀ x, v (e x) = u x := by
  choose f hf using fun x => sub (Set.mem_range_self (f := u) x)
  refine ⟨⟨⟨f,fun i j eq => u.injective
    ((hf i).symm.trans ((congrArg v eq).trans (hf j)))⟩,?_⟩,hf⟩
  intro i j
  change (graph q).Adj (f i) (f j) ↔ _
  rw [← v.map_rel_iff,hf,hf,u.map_rel_iff]

/-- Extend a concrete copy, recording the orbit of all its vertices
and one extra point. This is the back move in the isomorphism proof. -/
theorem cover (weak : GraphAge.WeaklyHomogeneous G) (m : Models G)
    (f : graph p ↪g G) (y : ℕ) :
    ∃ q, ∃ h : Initial p q, Valid q ∧ ∃ j : Fin q.1, ∀ g : graph q ↪g G,
      ∃ σ : G ≃g G, σ (g j) = y ∧ ∀ i, σ (g (h.emb i)) = f i := by
  obtain ⟨B,fin,sub,extend⟩ := weak (insert y (Set.range f)) ((Set.finite_range f).insert y)
  obtain ⟨q,h,k,old,range⟩ := label f fin (Set.subset_insert _ _ |>.trans sub)
  obtain ⟨j,hj⟩ : y ∈ Set.range k := range.symm ▸ sub (.inl rfl)
  let u : G.induce B ↪g G := SimpleGraph.Embedding.induce B
  obtain ⟨e,he⟩ := factor u k (by rw [range]; rintro _ ⟨x,rfl⟩; exact x.property)
  refine ⟨q,h,(inAge_iff m).mpr ⟨k⟩,j,fun g => ?_⟩
  obtain ⟨σ,hs⟩ := extend (g.comp e)
  have atPoint (i) (hi : k i ∈ insert y (Set.range f)) : σ (k i) = g i := by
    have eq : e ⟨k i,sub hi⟩ = i := k.injective (he _)
    exact (hs ⟨k i,hi⟩).trans (congrArg g eq)
  refine ⟨σ.symm,σ.symm_apply_eq.mpr ?_,fun i => σ.symm_apply_eq.mpr ?_⟩
  · rw [← hj]
    exact (atPoint j (by rw [hj]; exact .inl rfl)).symm
  · rw [← old i]
    exact (atPoint _ (by rw [old]; exact .inr (Set.mem_range_self i))).symm

/-- Extend an actual copy by a fresh vertex, fixing its orbit on
the old names. The result can be used for every formula on that tuple. -/
theorem strict_cover (weak : GraphAge.WeaklyHomogeneous G) (m : Models G)
    (f : graph p ↪g G) :
    ∃ q, ∃ h : Initial p q, p.1 < q.1 ∧ Valid q ∧ ∀ g : graph q ↪g G,
      ∃ σ : G ≃g G, ∀ i, σ (g (h.emb i)) = f i := by
  obtain ⟨y,hy⟩ := (Set.finite_range f).exists_notMem
  obtain ⟨q,h,v,j,c⟩ := cover weak m f y
  have lt : p.1 < q.1 := by
    obtain ⟨g⟩ := (inAge_iff m).mp v
    obtain ⟨σ,s,t⟩ := c g
    by_contra! le
    let i : Fin p.1 := ⟨j.val,j.isLt.trans_le le⟩
    exact hy ⟨i,(t i).symm.trans s⟩
  refine ⟨q,h,lt,v,fun g => ?_⟩
  obtain ⟨σ,_,a⟩ := c g
  exact ⟨σ,a⟩

/-- Density holds unconditionally. Effectivity concerns finding
these witnesses uniformly. -/
theorem witness_exists (weak : GraphAge.WeaklyHomogeneous G) (m : Models G)
    (hp : Valid p) : ∃ q, Witness G p q := by
  obtain ⟨f⟩ := (inAge_iff m).mp hp
  obtain ⟨q,h,lt,v,c⟩ := strict_cover weak m f
  refine ⟨q,h,lt,v,fun g k => ?_⟩
  obtain ⟨σ,a⟩ := c g
  obtain ⟨τ,b⟩ := c k
  exact ⟨σ.trans τ.symm,fun i hi =>
    τ.symm_apply_eq.mpr ((a ⟨i,hi⟩).trans (b ⟨i,hi⟩).symm)⟩

/-- Amalgamate over the named part of a witness. Outside that part
the two embeddings can overlap arbitrarily. -/
theorem amalgamate (m : Models G) {b w : Code} (hw : Witness G b w)
    (hp : Valid p) (hr : Valid r) (a : Initial w p) (c : Initial w r) :
    ∃ t, Valid t ∧ Initial p t ∧ Over b.1 r t := by
  obtain ⟨f⟩ := (inAge_iff m).mp hp
  obtain ⟨g⟩ := (inAge_iff m).mp hr
  obtain ⟨σ,hσ⟩ := hw.2.2.2 (g.comp c.emb) (f.comp a.emb)
  let u := σ.toEmbedding.comp g
  obtain ⟨t,d,k,old,range⟩ := label f ((Set.finite_range f).union (Set.finite_range u))
    Set.subset_union_left
  obtain ⟨e,he⟩ := factor u k (by rw [range]; exact Set.subset_union_right)
  refine ⟨t,(inAge_iff m).mpr ⟨k⟩,d,e,fun i hi => ?_⟩
  let j : Fin w.1 := ⟨i,hi.trans hw.2.1⟩
  have eq : e i = d.emb (a.emb j) :=
    k.injective ((he i).trans ((hσ j hi).trans (old _).symm))
  exact congrArg Fin.val eq

end VCSimpler.FO.Auxiliary.PrimeEffective
