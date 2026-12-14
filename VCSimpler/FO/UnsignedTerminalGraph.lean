module

public import VCSimpler.FO.UnsignedTerminalJoin
public import VCSimpler.FO.TriangleThinness

/-! # Passing from terminal codes to the countable fibres of the graph theory -/

@[expose] public section

namespace VCSimpler.FO

namespace Auxiliary.Terminal

open TriangleGraph TriangleGraph.NatModel FirstOrder FirstOrder.Language Ordinal Cardinal
open Unsigned.System.Terminal
open scoped Classical ENat

/-- The auxiliary isomorphism lifting step. No coherence between paths
is assumed beyond isomorphism of their surviving unsigned systems. -/
def Lifts : Prop :=
  ∀ {M N : Type} [Countable M] [Countable N] [lang.Structure M] [lang.Structure N]
    (l : Laws M) (r : Laws N) (c : l.order.Cofinal) (d : r.order.Cofinal)
    {p : ℕ → M} {q : ℕ → N} (hp : MarkedPath p) (hq : MarkedPath q),
    {x : M | ∀ s, ¬ InSort s x}.encard = {x : N | ∀ s, ¬ InSort s x}.encard →
    Nonempty (Unsigned.System.Iso (Survival.system (l := l) c hp)
      (Survival.system (l := r) d hq)) → Nonempty (M ≃[lang] N)

private theorem byCode {K : Type} [Countable K] (R : NatModel graphTheory → K → Prop)
    (same : ∀ M N k, R M k → R N k → Nonempty (M.graph ≃g N.graph)) :
    (isoClass '' {M | ∃ k, R M k}).Countable := by
  let S := {k | ∃ M, R M k}
  choose f hf using fun k : S => k.property
  apply (Set.countable_range fun k => isoClass (f k)).mono
  rintro _ ⟨M,⟨k,hk⟩,rfl⟩
  let z : S := ⟨k,M,hk⟩
  exact ⟨z,(isoClass_eq _ _).mpr (same _ _ k (hf z) hk)⟩

variable {α : Ordinal.{0}}

def InFibre (h : α < ω₁) (M : NatModel graphTheory) (k : ℕ∞ × ℕ) : Prop :=
  letI := T2.decode lang M.graph
  letI : DecidableEq {a // Owner M.graph a} := fun a b => Classical.propDecidable (a = b)
  unusedCount M.graph = k.1 ∧
    ∃ (l : Laws {a // Owner M.graph a}) (c : l.order.Cofinal) (p : ℕ → {a // Owner M.graph a})
      (hp : MarkedPath p), (Survival.system (l := l) c hp).IsHeight α ∧
      Unsigned.System.Terminal.index h (Survival.system (l := l) c hp) = k.2

/-- Even the full graph height fibre, including finite systems, is countable. -/
theorem height_fibre (lift : Lifts) (h : α < ω₁) :
    (isoClass '' {M : NatModel graphTheory | GraphHeight M.graph α}).Countable := by
  have same (M N : NatModel graphTheory) (k) (a : InFibre h M k) (b : InFibre h N k) :
      Nonempty (M.graph ≃g N.graph) := by
    let := T2.decode lang M.graph
    let := T2.decode lang N.graph
    obtain ⟨u,l,c,p,hp,hs,es⟩ := a
    obtain ⟨v,r,d,q,hq,ht,et⟩ := b
    exact (graph_iso_iff _ _ M.satisfies N.satisfies).mpr
      (lift l r c d hp hq (u.trans v.symm) (index_iso hs ht (es.trans et.symm)))
  apply (byCode (InFibre h) same).mono
  rintro _ ⟨M,hm,rfl⟩
  let := T2.decode lang M.graph
  obtain ⟨l,c,p,hp,hs⟩ := (show GraphHeight M.graph α from hm)
  exact ⟨M,⟨(_, _),rfl,l,c,p,hp,hs,rfl⟩,rfl⟩

theorem fibres (lift : Lifts) (α : Ordinal.{0}) (h : α < ω₁) :
    (isoClass '' {M : NatModel graphTheory | InfiniteSystemAt M.graph α}).Countable := by
  apply (height_fibre lift h).mono
  rintro _ ⟨M,hm,rfl⟩
  exact ⟨M,InfiniteSystemAt.graphHeight hm,rfl⟩

def FiniteAt (M : NatModel graphTheory) (k : ℕ∞ × FiniteCode) : Prop :=
  letI := T2.decode lang M.graph
  letI : DecidableEq {a // Owner M.graph a} := fun a b => Classical.propDecidable (a = b)
  unusedCount M.graph = k.1 ∧
    ∃ (l : Laws {a // Owner M.graph a}) (c : l.order.Cofinal) (p : ℕ → {a // Owner M.graph a})
      (hp : MarkedPath p) (_fin : Finite (Survival.Point l p)),
      finiteCode (Survival.system (l := l) c hp) = k.2

theorem finite_systems (lift : Lifts) :
    (isoClass '' {M : NatModel graphTheory | ∃ k, FiniteAt M k}).Countable := by
  apply byCode
  intro M N k a b
  let := T2.decode lang M.graph
  let := T2.decode lang N.graph
  obtain ⟨u,l,c,p,hp,fs,es⟩ := a
  obtain ⟨v,r,d,q,hq,ft,et⟩ := b
  exact (graph_iso_iff _ _ M.satisfies N.satisfies).mpr
    (lift l r c d hp hq (u.trans v.symm) (finite_iso (es.trans et.symm)))

/-- The exceptional counting input need only handle graphs without a
cofinal marked system. All finite systems are already accounted for. -/
theorem exceptional (lift : Lifts)
    (missing : (isoClass '' {M : NatModel graphTheory | ¬ ∃ α, GraphHeight M.graph α}).Countable) :
    (isoClass '' {M : NatModel graphTheory | ¬ ∃ α, InfiniteSystemAt M.graph α}).Countable := by
  apply (missing.union (finite_systems lift)).mono
  rintro _ ⟨M,hm,rfl⟩
  by_cases h : ∃ α, GraphHeight M.graph α
  · obtain ⟨α,h⟩ := h
    let := T2.decode lang M.graph
    obtain ⟨l,c,p,hp,hs⟩ := h
    let _ : DecidableEq {a // Owner M.graph a} := fun a b => Classical.propDecidable (a = b)
    have fin : Finite (Survival.Point l p) := by
      by_contra! inf
      exact hm ⟨α,l,c,p,hp,inf,hs⟩
    exact Or.inr ⟨M,⟨(_, _),rfl,l,c,p,hp,fin,rfl⟩,rfl⟩
  · exact Or.inl ⟨M,h,rfl⟩

/-- Assemble the graph counting conclusion from the lifting, exceptional
and high-depth agreement steps, isolating the systems of fixed height. -/
theorem countingAndMatching (lift : Lifts)
    (missing : (isoClass '' {M : NatModel graphTheory | ¬ ∃ α, GraphHeight M.graph α}).Countable)
    (agree : ∀ ξ < ω₁, ∀ (M N : NatModel graphTheory) (α β : Ordinal.{0}),
      InfiniteSystemAt M.graph α → InfiniteSystemAt N.graph β → ξ ≤ α → ξ ≤ β →
      unusedCount M.graph = unusedCount N.graph → Agree ξ M.graph N.graph) :
    CountingAndMatching :=
  ⟨exceptional lift missing,fibres lift,agree⟩

end Auxiliary.Terminal

end VCSimpler.FO
