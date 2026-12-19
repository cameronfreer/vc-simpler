module

public import VCSimpler.FO.TriangleComputeData
public import Mathlib.Logic.Equiv.Nat

/-! # Numbering the centers and pairs of tips on the natural numbers -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Frame.Effective

/-- The even numbers name the centers. The odd numbers name tips in pair order. -/
def number : ℕ ≃ Vertex ℕ :=
  Equiv.natSumNatEquivNat.symm.trans
    (Equiv.sumCongr (Equiv.refl ℕ) (Equiv.boolProdNatEquivNat.symm.trans (Equiv.prodComm _ _)))

open Primrec in
theorem prim_number : Primrec number := by
  have tip : Primrec fun n : ℕ => (Sum.inr (n.div2, n.bodd) : Vertex ℕ) :=
    sumInr.comp (nat_div2.pair nat_bodd)
  apply (nat_bodd.cond (tip.comp nat_div2) (sumInl.comp nat_div2)).of_eq
  intro n
  simp only [number, Equiv.trans_apply, Equiv.natSumNatEquivNat_symm_apply]
  cases n.bodd <;> rfl

open Primrec in
theorem prim_number_symm : Primrec number.symm := by
  have tip : Primrec fun d : Dot => Nat.bit d.2 d.1 :=
    (snd.cond (nat_double_succ.comp fst) (nat_double.comp fst)).of_eq
      fun ⟨_, b⟩ => by cases b <;> rfl
  apply ((Primrec.id (α := Vertex ℕ)).sumCasesOn (nat_double.comp snd).to₂
    (nat_double_succ.comp (tip.comp snd)).to₂).of_eq
  rintro (n | d) <;> rfl

def numbered (G : SimpleGraph (Vertex ℕ)) : SimpleGraph ℕ := G.comap number

section Transport

variable {V W X : Type} {G : SimpleGraph W} (e : V ≃ W)

private theorem owner_comap (x : V) : Owner (G.comap e) x ↔ Owner G (e x) := by
  constructor
  · exact fun h => h.map (SimpleGraph.Iso.comap e G).toEmbedding
  · intro h
    have r : Owner (G.comap e) (e.symm (e x)) :=
      h.map (SimpleGraph.Iso.comap e G).symm.toEmbedding
    rwa [e.symm_apply_apply] at r

private theorem laws_comap (h : Laws G) : Laws (G.comap e) where
  cover x := by
    obtain ⟨y, z, t⟩ := h.cover (e x)
    exact ⟨e.symm y, e.symm z, by simpa only [Tri, SimpleGraph.comap_adj, e.apply_symm_apply] using t⟩
  unique {x y z} t := by
    simp only [owner_comap]
    exact h.unique (x := e x) (y := e y) (z := e z) t
  incident {o x} ho hx := by
    obtain ⟨y, t⟩ := h.incident ((owner_comap e o).mp ho) (x := e x) hx
    exact ⟨e.symm y, by simpa only [Tri, SimpleGraph.comap_adj, e.apply_symm_apply] using t⟩

/-- Bring a newly completed test back to the numbered vertices, preserving both rows. -/
private theorem newTest_comap {D A B : Set V} {o : V} {k : ℕ} {i : Fin k} {c : Fin k → W}
    (t : NewTest G (e.symm ⁻¹' D) (e.symm ⁻¹' A) (e.symm ⁻¹' B) (e o) i c) :
    NewTest (G.comap e) D A B o i (e.symm ∘ c) := by
  obtain ⟨inj, at_i, a, b, old, cross⟩ := t
  refine ⟨e.symm.injective.comp inj, by simp [at_i], e.symm ∘ a, e.symm ∘ b, ?_, ?_⟩
  · intro j hj
    obtain ⟨ha, hb, ho, tr, links⟩ := old j hj
    refine ⟨ha, hb, ?_, ?_, ?_⟩
    · simpa only [Function.comp_apply, owner_comap, e.apply_symm_apply] using ho
    · simpa only [Function.comp_apply, Tri, SimpleGraph.comap_adj, e.apply_symm_apply] using tr
    · simpa only [Links, Function.comp_apply, Set.mem_preimage] using links
  · intro j l hj hl ne
    simpa only [Links, Function.comp_apply, Set.mem_ofPred_eq, SimpleGraph.comap_adj,
      e.apply_symm_apply] using cross j l hj hl ne

private theorem t3_comap {P : Tests X} {u : X → W} (h : T3 G (onCenters u P)) :
    T3 (G.comap e) (onCenters (e.symm ∘ u) P) := by
  intro o ho D A B fin cl sa sb ia ib dis foreign ok
  have closed : ClosedTips G (e.symm ⁻¹' D) := by
    intro x hx
    obtain ⟨z, y, hz, t, hy⟩ := cl (e.symm x) hx
    refine ⟨e z, e y, (owner_comap e z).mp hz, ?_, ?_⟩
    · simpa only [Tri, SimpleGraph.comap_adj, e.apply_symm_apply] using t
    · simpa only [Set.mem_preimage, e.symm_apply_apply] using hy
  have ind {S : Set V} (hs : Independent (G.comap e) S) : Independent G (e.symm ⁻¹' S) := by
    intro x hx y hy
    simpa only [SimpleGraph.comap_adj, e.apply_symm_apply] using hs (x := e.symm x) hx
      (y := e.symm y) hy
  have out : ∀ x ∈ (e.symm ⁻¹' A) ∪ (e.symm ⁻¹' B), ¬ G.Adj (e o) x := by
    intro x hx
    simpa only [SimpleGraph.comap_adj, e.apply_symm_apply] using foreign (e.symm x) hx
  have check : ∀ k, 6 ≤ k → ∀ i c, NewTest G (e.symm ⁻¹' D) (e.symm ⁻¹' A)
      (e.symm ⁻¹' B) (e o) (k := k) i c → onCenters u P k c := by
    intro k hk i c t
    obtain ⟨v, eq, yes⟩ := ok k hk i _ (newTest_comap e t)
    exact ⟨v, funext fun j => e.symm.injective (congrFun eq j), yes⟩
  obtain ⟨x, y, t, nx, ny, adj⟩ := h (e o) ((owner_comap e o).mp ho) _ _ _
    (fin.preimage e.symm.injective.injOn) closed (Set.preimage_mono sa) (Set.preimage_mono sb)
    (ind ia) (ind ib) (dis.preimage e.symm) out check
  refine ⟨e.symm x, e.symm y, ?_, nx, ny, ?_⟩
  · simpa only [Tri, SimpleGraph.comap_adj, e.apply_symm_apply] using t
  · intro z hz
    simpa only [SimpleGraph.comap_adj, Set.mem_preimage, e.apply_symm_apply, e.symm_apply_apply]
      using adj (e z) (by simpa only [Set.mem_preimage, e.symm_apply_apply] using hz)

/-- A bijective renumbering transports a presentation with its original test predicate. -/
theorem presents_comap {P : Tests X} {u : X → W} (p : Presents G u P) :
    Presents (G.comap e) (e.symm ∘ u) P where
  laws := laws_comap e p.laws
  inj := e.symm.injective.comp p.inj
  owner x := by
    rw [owner_comap, p.owner]
    exact exists_congr fun _ => e.eq_symm_apply.symm
  sound := by
    intro k hk c a b t
    obtain ⟨v, eq, yes⟩ := p.sound k hk _ _ _ (t.map (SimpleGraph.Iso.comap e G).toEmbedding)
    refine ⟨v, ?_, yes⟩
    change u ∘ v = e ∘ c at eq
    exact funext fun j => (congrArg e.symm (congrFun eq j)).trans (e.symm_apply_apply _)
  ext := t3_comap e p.ext

end Transport

theorem numbered_presents {P : Tests ℕ} {G : SimpleGraph (Vertex ℕ)}
    (p : Presents G Sum.inl P) : Presents (numbered G) (number.symm ∘ Sum.inl) P :=
  presents_comap number p

end VCSimpler.FO.TriangleGraph.Frame.Effective
