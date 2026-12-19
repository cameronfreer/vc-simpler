module

public import VCSimpler.FO.AuxiliaryCenterDiagram
public import VCSimpler.FO.TriangleEffectiveTestsSound

/-! # Putting an auxiliary tuple first in a graph presentation

In the uniform presentation the centers occur at the even addresses.
Permuting just the first `2 * n` vertices lets a graph decision procedure
use the first `n` parameters of the auxiliary structure in the same order.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Recovery

open FirstOrder FirstOrder.Language TriangleGraph
open TriangleGraph.Frame.Effective (Correct presents_comap)
open TriangleGraph.EffectiveTests.Translate (Good)
open scoped EffectiveDiagram EffectiveSearch.Graph

def address (n x : ℕ) :=
  if x < n then 2*x else if x < 2*n then 2*(x-n)+1 else x

theorem address_bijective (n : ℕ) : Function.Bijective (address n) := by
  constructor
  · intro a b h
    unfold address at h
    split_ifs at h <;> omega
  · intro b
    refine ⟨if b < 2*n then (if b % 2 = 0 then b/2 else n+b/2) else b, ?_⟩
    unfold address
    split_ifs <;> omega

noncomputable def front (n : ℕ) : ℕ ≃ ℕ := Equiv.ofBijective _ (address_bijective n)

open Primrec in
theorem prim_front : Primrec₂ fun n => ⇑(front n) := by
  have twice := nat_mul.comp (const 2) (fst (α := ℕ) (β := ℕ))
  exact Primrec.ite (nat_lt.comp snd fst) (nat_mul.comp (const 2) snd)
    (ite (nat_lt.comp snd twice)
      (succ.comp (nat_mul.comp (const 2) (nat_sub.comp snd fst))) snd)

theorem front_centers (n : ℕ) (j : Fin n) :
    (front n).symm (centerNumber j) = j := by
  rw [Equiv.symm_apply_eq]
  change Equiv.natSumNatEquivNat (Sum.inl j.val) = address n j
  rw [Equiv.natSumNatEquivNat_apply]
  exact (ite_eq_left j.isLt).symm

variable {G : SimpleGraph ℕ} {u : ℕ → ℕ} {n : ℕ}

set_option linter.concreteInstances false in
/-- Every simultaneous translation can be evaluated on the vertices
corresponding to the original parameters. -/
theorem realize_translation [L : lang.Structure ℕ] (p : Presents G u (reports lang ℕ))
    (φ : EffectiveDiagram.Form n) {b : ℕ} (ok : Good (n,φ.code,b)) :
    ∃ ψ : GraphValidity.Form n, ψ.code = b ∧
      (letI := HubFormulas.model G
       ψ.Realize default (u ∘ Fin.val) ↔ φ.Realize default Fin.val) := by
  let := HubFormulas.model G
  let := T2.decode lang G
  obtain ⟨χ,ψ,e,d,h⟩ := ok
  have eq : χ = φ := BoundedFormula.code_injective e
  subst χ
  have same : onCenters G u = L := by
    apply Language.Structure.ext
    · funext k R
      nomatch R
    · funext k R v
      exact propext ((T2.read p R true v).trans (iff_true_right rfl))
  subst L
  let := onCenters G u
  let g := iso (G := G) (c := u) ⟨p.inj,p.owner⟩
  have tr := h ℕ G (g ∘ Fin.val)
  have step := StrongHomClass.realize_boundedFormula g φ
    (v := (default : Empty → ℕ)) (xs := Fin.val)
  rw [show g ∘ (default : Empty → ℕ) = default from Subsingleton.elim _ _] at step
  refine ⟨ψ,d,?_⟩
  exact (iff_of_eq (congrArg (fun v => ψ.Realize v (u ∘ Fin.val))
    (Subsingleton.elim _ _))).trans (tr.trans step)

variable {ι : Type} [Primcodable ι] {A : ι → EffectiveDiagram.Atom → Prop}

/-- The indices are the input model and the number of parameters. -/
noncomputable def family (A : ι → EffectiveDiagram.Atom → Prop) (p : ι × ℕ) :
    SimpleGraph ℕ := (graphOfDiagram (A p.1)).comap (front p.2)

open Computable in
theorem computable_family (ha : ComputablePred fun p : ι × EffectiveDiagram.Atom => A p.1 p.2) :
    ComputablePred fun p : (ι × ℕ) × ℕ × ℕ => (family A p.1).Adj p.2.1 p.2.2 := by
  obtain ⟨d,hd⟩ := graphOfDiagram_uniform ha
  let f := fun p : (ι × ℕ) × ℕ × ℕ =>
    (p.1.1, front p.1.2 p.2.1, front p.1.2 p.2.2)
  have hf : Computable f := (fst.comp fst).pair
    ((prim_front.to_comp.comp (snd.comp fst) (fst.comp snd)).pair
      (prim_front.to_comp.comp (snd.comp fst) (snd.comp snd)))
  exact ⟨fun p => d (f p), hd.comp hf⟩

end VCSimpler.FO.Auxiliary.Recovery
