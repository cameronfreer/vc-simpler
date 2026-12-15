module

public import VCSimpler.FO.AuxiliaryContinuousRecoveryCenters
public import TauCeti.Computability.RE

/-! # Uniform recovery of the centers

Both roles have finite witnesses in the adjacency relation. Once ownership
is decidable, the center of rank `n` can be found by counting earlier owners.
-/

public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language TriangleGraph

variable {ι : Type} [Primcodable ι] {G : ι → SimpleGraph ℕ}

private theorem computable_preimage {α β : Type} [Primcodable α] [Primcodable β]
    {P : β → Prop} (h : ComputablePred P) {f : α → β} (hf : Computable f) :
    ComputablePred fun x => P (f x) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨fun x => d (f x), hd.comp hf⟩

private theorem computable_tri
    (adj : ComputablePred fun p : ι × ℕ × ℕ => (G p.1).Adj p.2.1 p.2.2)
    {α : Type} [Primcodable α] {i : α → ι} {x y z : α → ℕ}
    (hi : Primrec i) (hx : Primrec x) (hy : Primrec y) (hz : Primrec z) :
    ComputablePred fun a => Tri (G (i a)) (x a) (y a) (z a) :=
  (computable_preimage adj (hi.pair (hx.pair hy)).to_comp).and
    ((computable_preimage adj (hi.pair (hx.pair hz)).to_comp).and
      (computable_preimage adj (hi.pair (hy.pair hz)).to_comp))

open Primrec in
/-- Adjacency suffices to distinguish centers from tips, uniformly in the graph. -/
theorem computable_owner
    (models : ∀ i, letI := HubFormulas.model (G i); ℕ ⊨ graphTheory)
    (adj : ComputablePred fun p : ι × ℕ × ℕ => (G p.1).Adj p.2.1 p.2.2) :
    ComputablePred fun p : ι × ℕ => Owner (G p.1) p.2 := by
  have owners : REPred fun p : ι × ℕ => Owner (G p.1) p.2 := by
    let W := (ι × ℕ) × (ℕ × ℕ) × ℕ × ℕ
    have a : Primrec fun p : W => p.2.1.1 := fst.comp (fst.comp snd)
    have b : Primrec fun p : W => p.2.1.2 := snd.comp (fst.comp snd)
    have c : Primrec fun p : W => p.2.2.1 := fst.comp (snd.comp snd)
    have d : Primrec fun p : W => p.2.2.2 := snd.comp (snd.comp snd)
    have h : ComputablePred fun p : W =>
        Tri (G p.1.1) p.1.2 p.2.1.1 p.2.1.2 ∧ Tri (G p.1.1) p.1.2 p.2.2.1 p.2.2.2 ∧
          p.2.2.1 ≠ p.2.1.1 ∧ p.2.2.1 ≠ p.2.1.2 := by
      apply ComputablePred.and (computable_tri adj (fst.comp fst) (snd.comp fst) a b)
      apply ComputablePred.and (computable_tri adj (fst.comp fst) (snd.comp fst) c d)
      exact (Primrec.eq.comp c a).computablePred.not.and (Primrec.eq.comp c b).computablePred.not
    exact (REPred.exists h.to_re).of_eq fun p => by simp only [Owner, Prod.exists]
  have tips : REPred fun p : ι × ℕ => Tip (G p.1) p.2 := by
    have h : REPred fun p : (ι × ℕ) × ℕ × ℕ =>
        Owner (G p.1.1) p.2.1 ∧ Tri (G p.1.1) p.2.1 p.1.2 p.2.2 := by
      apply REPred.and
      · exact Partrec.comp owners ((fst.comp fst).pair (fst.comp snd)).to_comp
      · exact (computable_tri adj (fst.comp fst) (fst.comp snd) (snd.comp fst)
          (snd.comp snd)).to_re
    exact (REPred.exists h).of_eq fun p => by simp only [Tip, Prod.exists]
  exact ComputablePred.computable_iff_re_compl_re'.mpr
    ⟨owners, tips.of_eq fun p => (graph_partition (G p.1) (models p.1)).roles p.2⟩

open Computable in
private theorem computable_count {P : ι → ℕ → Prop} [DecidableRel P]
    (hp : ComputablePred fun p : ι × ℕ => P p.1 p.2) :
    Computable₂ fun i => Nat.count (P i) := by
  have step : Computable₂ fun p : ι × ℕ => fun q : ℕ × ℕ =>
      q.2 + if P p.1 q.1 then 1 else 0 := by
    apply Computable₂.mk
    apply Primrec.nat_add.to_comp.comp (snd.comp snd)
    exact ((hp.decide.comp ((fst.comp fst).pair (fst.comp snd))).cond
      (Computable.const 1) (Computable.const 0)).of_eq fun _ => by simp [Bool.cond_eq_ite]
  refine Computable₂.mk ((Computable.nat_rec snd (Computable.const 0) step).of_eq ?_)
  rintro ⟨i, n⟩
  induction n with
  | zero => exact (Nat.count_zero _).symm
  | succ n ih => simp only [Nat.count_succ, ih]

open Computable in
private theorem computable_nth {P : ι → ℕ → Prop}
    (hp : ComputablePred fun p : ι × ℕ => P p.1 p.2)
    (inf : ∀ i, (Set.ofPred (P i)).Infinite) :
    Computable₂ fun i => Nat.nth (P i) := by
  classical
  let test (p : ι × ℕ) (x : ℕ) := P p.1 x ∧ Nat.count (P p.1) x = p.2
  have ht : ComputablePred fun p : (ι × ℕ) × ℕ => test p.1 p.2 :=
    (computable_preimage hp ((fst.comp fst).pair snd)).and
      (Primrec.eq.decide.to_comp.comp
        ((computable_count (P := P) hp).comp (fst.comp fst) snd) (snd.comp fst)).computablePred
  have ex (p : ι × ℕ) : ∃ x, test p x :=
    ⟨_, Nat.nth_mem_of_infinite (inf p.1) p.2, Nat.count_nth_of_infinite (inf p.1) p.2⟩
  refine Computable₂.mk ((Computable.find (P := test) ht ex).of_eq fun p => ?_)
  obtain ⟨hx, he⟩ := Nat.find_spec (ex p)
  exact (Nat.nth_count hx).symm.trans (congrArg (Nat.nth (P p.1)) he)

/-- Compute the very same increasing enumeration used by the continuous inverse. -/
theorem computable_enumerateCenters {H : ι → NatModel graphTheory}
    (adj : ComputablePred fun p : ι × ℕ × ℕ => (H p.1).graph.Adj p.2.1 p.2.2) :
    Computable₂ fun i => enumerateCenters (H i) :=
  computable_nth (P := fun i => Owner (H i).graph)
    (computable_owner (G := fun i => (H i).graph) (fun i => (H i).satisfies) adj)
    fun i => Set.infinite_coe_iff.mp (graph_partition (H i).graph (H i).satisfies).centers

end VCSimpler.FO.Auxiliary
