module

public import VCSimpler.FO.AuxiliaryOrbitCertificatesSound
public import VCSimpler.FO.AuxiliaryOrbitCertificatesEncode
public import VCSimpler.FO.AuxiliaryEffectiveMapsScheme

/-! # Cofinality of the enumerable family of orbit certificates -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.OrbitCertificates

open FirstOrder FirstOrder.Language EffectiveLegal AgeProof PrimeEffective EffectiveSearch
open EffectiveAge PrimeModel TriangleGraph TriangleGraph.CutLift
open scoped EffectiveSearch.Graph

variable {p : Code} {G : SimpleGraph ℕ} {test : Sample → Prop}

/-- Complete tips to triangles and take a window on the resulting owners.
A finite orbit extension then forces all four batches on every embedding. -/
theorem dense (M : Models G) (c : GraphCandidate G) (ok : ChecksRest MapBlockLaws test)
    (hp : Valid p) : ∃ q b, cert test p q b := by
  let := T2.decode lang G
  obtain ⟨f⟩ := (inAge_iff M).mp hp
  have L := ((TriangleGraph.model_iff theory G).mp M).1
  have locate (i : Fin p.1) : ∃ o : Center G, ∃ y, f i = o.val ∨ Tri G o.val (f i) y := by
    by_cases h : Owner G (f i)
    · exact ⟨⟨_,h⟩,f i,.inl rfl⟩
    obtain ⟨o,y,ho,t⟩ := (tip_iff L _).mpr h
    exact ⟨⟨o,ho⟩,y,.inr t⟩
  choose o y hy using locate
  obtain ⟨h,m,D,E,z,t,fin,sub,w⟩ := exists_window (M := Center G) c (Set.finite_range o)
  let B := Set.range f ∪ Set.range y ∪ Subtype.val '' E
  have fb : B.Finite := ((Set.finite_range f).union (Set.finite_range y)).union (fin.image _)
  obtain ⟨r,i,g,old,range⟩ := label f fb (fun _ h => .inl (.inl h))
  have hit (x : E) : x.val.val ∈ Set.range g := by
    rw [range]; exact .inr ⟨_,x.property,rfl⟩
  choose u hu using hit
  obtain ⟨q,j,lt,vq,ext⟩ := strict_cover (c.weak_limit M).1 M g
  let e : E ↪ Fin q.1 := ⟨fun x => j.emb (u x),by
    intro x x' eq
    exact Subtype.ext (Subtype.ext ((hu x).symm.trans
      ((congrArg g (j.emb.injective eq)).trans (hu x'))))⟩
  have agree (b : graph q ↪g G) : ∃ σ : G ≃g G, ∀ x : E, σ x.val.val = b (e x) := by
    obtain ⟨σ,hσ⟩ := ext b
    exact ⟨σ.symm,fun x => σ.symm_apply_eq.mpr ((hσ (u x)).trans (hu x)).symm⟩
  refine ⟨q,encode M ok (i.trans j) (i.1.trans_lt lt) vq fin e agree w ?_⟩
  intro a
  let x : D := ⟨o a,sub (Set.mem_range_self a)⟩
  let v := includeSet w.sub x
  have hv : g (u v) = (o a).val := hu v
  rcases hy a with eq | tri
  · exact .inl ⟨x,congrArg j.emb (g.injective ((old a).trans (eq.trans hv.symm)))⟩
  have mem : y a ∈ Set.range g := by
    rw [range]; exact .inl (.inr (Set.mem_range_self a))
  obtain ⟨k,hk⟩ := mem
  have tr : Tri (graph r) (u v) (i.emb a) k := by
    unfold Tri
    rw [← g.map_rel_iff,← g.map_rel_iff,← g.map_rel_iff,hv,old,hk]
    exact tri
  exact .inr ⟨x,j.emb k,j.emb.map_rel_iff.mpr tr.1,j.emb.map_rel_iff.mpr tr.2.1,
    j.emb.map_rel_iff.mpr tr.2.2⟩

/-- The only recognition input beyond the graph theory is the finite
table check already used for the S5 request scheme. -/
theorem supply (M : Models G) (c : GraphCandidate G)
    (ok : ChecksRest MapBlockLaws test) (pt : PrimrecPred test)
    (ha : REPred (consequences graphTheory)) : Supply G := by
  refine ⟨fun x => ∃ b, cert test x.1 x.2 b,REPred.exists (re_cert pt ha),
    fun _ hp => dense M c ok hp,?_⟩
  rintro p q _ ⟨b,hb⟩
  exact sound M c ok hb

/-- Use the concrete S3 and S4 algorithms to discharge all the finite
legality checks. Only the graph consequence enumeration remains. -/
theorem enumerableBases (ha : REPred (consequences graphTheory)) : EnumerableBases := by
  obtain ⟨M,c,w,_⟩ := exists_weak_limit
  exact (supply_iff M.satisfies w).mp (supply M.satisfies c
    (checksRest_of_checks checksPermitted EffectiveMaps.checksMaps)
    (primrec_typedRows.and ((primrec_queryAll primrec_permitted).and
      EffectiveMaps.primrec_checkS4)) ha)

universe u

theorem computable_prime (ha : REPred (consequences graphTheory)) :
    ∃ M : NatModel graphTheory, ComputableAdjacency M.graph ∧ ElementaryDiagram M.graph ∧
      GraphCandidate M.graph ∧
      letI := HubFormulas.model M.graph
      ∀ (Y : Type u) [HubFormulas.lang.Structure Y], Y ⊨ graphTheory →
        Nonempty (ℕ ↪ₑ[HubFormulas.lang] Y) :=
  exists_computable_prime ha (enumerableBases ha)

end VCSimpler.FO.Auxiliary.OrbitCertificates
