module

public import VCSimpler.FO.AuxiliaryPrimeEffectiveWitness

/-! # Finite criteria for the effective prime construction

The certificate need only guarantee weak amalgamation over the original
tuple. No algorithm for recognizing all orbit witnesses is required.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeEffective

open EffectiveAge AgeProof PrimeModel

/-- Both graphs extend q, but their amalgam must agree only on p.
All quantifiers here range over finite graph codes and finite maps. -/
def Base (p q : Code) : Prop :=
  Initial p q ∧ p.1 < q.1 ∧ Valid q ∧
    ∀ r t, Valid r → Valid t → Initial q r → Initial q t →
      ∃ u, Valid u ∧ Initial r u ∧ Over p.1 t u

/-- A computably enumerable family of weak amalgamation witnesses,
cofinal over the coded age. -/
def EnumerableBases : Prop :=
  ∃ W : Code × Code → Prop, REPred W ∧
    (∀ p, Valid p → ∃ q, W (p,q)) ∧
    ∀ p q, Valid p → W (p,q) → Base p q

variable {p q : Code} {G : SimpleGraph ℕ}

theorem Witness.base (h : Witness G p q) (m : Models G) : Base p q :=
  ⟨h.1,h.2.1,h.2.2.1,fun _ _ hr ht ir it => amalgamate m h hr ht ir it⟩

/-- To compare two copies, first extend each to a finite orbit
diagram. Amalgamate those diagrams and read both automorphisms. -/
theorem Base.witness (h : Base p q) (m : Models G) (weak : GraphAge.WeaklyHomogeneous G) :
    Witness G p q := by
  refine ⟨h.1,h.2.1,h.2.2.1,fun f g => ?_⟩
  obtain ⟨r,ir,vr,_,cr⟩ := cover weak m f 0
  obtain ⟨t,it,vt,_,ct⟩ := cover weak m g 0
  obtain ⟨u,vu,inc,e,fix⟩ := h.2.2.2 r t vr vt ir it
  obtain ⟨k⟩ := (inAge_iff m).mp vu
  obtain ⟨σ,_,a⟩ := cr (k.comp inc.emb)
  obtain ⟨τ,_,b⟩ := ct (k.comp e)
  refine ⟨σ.symm.trans τ,fun i hi => ?_⟩
  have eq : e (it.emb i) = inc.emb (ir.emb i) := Fin.ext (fix _ hi)
  change τ (σ.symm (f i)) = g i
  have old : σ.symm (f i) = k (inc.emb (ir.emb i)) := σ.symm_apply_eq.mpr (a i).symm
  rw [old,← eq]
  exact b i

theorem supply_iff (m : Models G) (weak : GraphAge.WeaklyHomogeneous G) :
    Supply G ↔ EnumerableBases := by
  constructor
  · rintro ⟨W,re,dense,sound⟩
    exact ⟨W,re,dense,fun p q hp w => (sound p q hp w).base m⟩
  · rintro ⟨W,re,dense,sound⟩
    exact ⟨W,re,dense,fun p q hp w => (sound p q hp w).witness m weak⟩

/-- The finite witnesses exist unconditionally for this particular age. -/
theorem base_exists (hp : Valid p) : ∃ q, Base p q := by
  obtain ⟨M,a⟩ := exists_graph
  obtain ⟨q,h⟩ := witness_exists (a.weak_limit M.satisfies).1 M.satisfies hp
  exact ⟨q,h.base M.satisfies⟩

/-- An equivalent input when certificates are supplied as a search
procedure. -/
theorem enumerableBases_iff (age : ComputablePred Valid) :
    EnumerableBases ↔ ∃ w : Code → Code, Computable w ∧ ∀ p, Valid p → Base p (w p) := by
  obtain ⟨M,a⟩ := exists_graph
  constructor
  · intro s
    obtain ⟨w,c,h⟩ := ((supply_iff M.satisfies (a.weak_limit M.satisfies).1).mpr s).selector age
    exact ⟨w,c,fun p hp => (h p hp).base M.satisfies⟩
  · rintro ⟨w,c,h⟩
    have re : ComputablePred fun z : Code × Code => w z.1 = z.2 :=
      preimage (Primrec.eq (α := Code)).computablePred ((c.comp .fst).pair .snd)
    exact ⟨_,re.to_re,fun p _ => ⟨w p,rfl⟩,fun p q hp e => (show w p = q from e) ▸ h p hp⟩

end VCSimpler.FO.Auxiliary.PrimeEffective
