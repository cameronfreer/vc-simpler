module

public import VCSimpler.FO.AuxiliaryOrbitCertificatesGraph

/-! # Soundness of the numerical orbit recognizer -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.OrbitCertificates

open FirstOrder FirstOrder.Language EffectiveLegal EffectiveSearch AgeProof PrimeEffective
open EffectiveAge PrimeModel TriangleGraph TriangleGraph.CutLift Restriction
open EffectiveDiagram (Spans number read)

variable {p q : Code} {G : SimpleGraph ℕ} {test : Sample → Prop}

/-- The finite checks suffice for an actual orbit witness, uniformly in
the graph presentation of the prime candidate. -/
theorem sound (M : Models G) (c : GraphCandidate G) (ok : ChecksRest MapBlockLaws test)
    {b : Data} (hb : cert test p q b) : Witness G p q := by
  let := T2.decode lang G
  have C : Candidate (Center G) := c
  obtain ⟨⟨h,m⟩,⟨d,l⟩,⟨z,t⟩,U,T⟩ := b
  obtain ⟨init,lt,vq,le,sub,wh,sm,big,cmp,own,small,large,marks⟩ := hb
  let I := {i : Fin q.1 // i.val ∈ l}
  let K := {i : Fin q.1 // i.val ∈ d}
  let e : I ↪ Fin q.1 := ⟨Subtype.val,Subtype.val_injective⟩
  let j : K ↪ I := ⟨fun i => ⟨i.val,sub _ i.property⟩,
    fun _ _ eq => Subtype.ext (congrArg (fun x : I => x.val) eq)⟩
  have sp : Spans e l := by
    intro i
    exact ⟨fun hi => ⟨⟨⟨i,List.mem_range.mp ((List.mem_sublists'.mp big.1).subset hi)⟩,hi⟩,rfl⟩,
      fun ⟨x,hx⟩ => hx ▸ x.property⟩
  have sd : Spans (j.trans e) d := by
    intro i
    exact ⟨fun hi => ⟨⟨⟨i,List.mem_range.mp ((List.mem_sublists'.mp sm.1).subset hi)⟩,hi⟩,rfl⟩,
      fun ⟨x,hx⟩ => hx ▸ x.property⟩
  let a : (graph q ↪g G) → I → Center G := fun f i =>
    ⟨f (e i),(centerBatch_iff M sp).mp own f i⟩
  have la := (batch_iff M sp (m+1) T a (fun _ _ => rfl)).mp large
  have sa := (batch_iff M sd (h+1) U (fun f => a f ∘ j) (fun _ _ => rfl)).mp small
  obtain ⟨v,rfl⟩ := (sp _).mp cmp.1
  have path (i : ℕ) : ∃ x, i ≤ m → z.getD i 0 = number e x := by
    by_cases hi : i ≤ m
    · obtain ⟨x,hx⟩ := (sp _).mp (cmp.2.1 i (List.mem_range.mpr (by omega)))
      exact ⟨x,fun _ => hx.symm⟩
    exact ⟨v,fun h => (hi h).elim⟩
  choose u hu using path
  have mk := (markBatch_iff M (fun f => a f ∘ u) (e ∘ u)
    (fun i hi => (hu i hi).symm) (fun _ _ => rfl)).mp marks
  refine ⟨init,lt,vq,fun f g => ?_⟩
  have eq := eq_diagram rfl (la f)
  obtain ⟨cl,keep⟩ := (ready_iff ok C.choose sp big.1 big.2.1 eq (la f).1).mp big
  obtain ⟨cs,ks⟩ := (ready_iff ok C.choose sd sm.1 sm.2.1
    (eq_diagram rfl (sa f)) (sa f).1).mp sm
  obtain ⟨top,par,low,cut⟩ := (compares_iff sp sd le big.2.1 eq u hu v).mp cmp
  have w : Window h m (Set.range (a f ∘ j)) (Set.range (a f)) (a f ∘ u) (a f v) := by
    refine ⟨le,Set.range_comp_subset_range _ _,cs,cl,?_,?_,⟨mk f,par⟩,
      fun i _ => Set.mem_range_self (u i),top,?_,?_⟩
    · rintro _ ⟨i,rfl⟩; exact ks i
    · rintro _ ⟨i,rfl⟩; exact keep i
    · rintro _ ⟨i,rfl⟩; exact low i
    · rintro _ ⟨i,rfl⟩ k hk nk
      obtain ⟨r,hr⟩ := cut i k hk nk
      exact ⟨_,Set.mem_range_self r,hr⟩
  have same : (diagram (m+1) (a f)).Matches (a g) := eq ▸ la g
  obtain ⟨σ,hs⟩ := w.orbit C (Set.finite_range _) (la f).1 rfl same
    (fun i hi => ⟨u i,mk f i hi,mk g i hi⟩)
  exact lift M init sd wh f g (a f ∘ j) (fun _ => rfl) σ fun i =>
    congrArg Subtype.val (hs (j i) (Set.mem_range_self (f := a f ∘ j) i))

end VCSimpler.FO.Auxiliary.OrbitCertificates
