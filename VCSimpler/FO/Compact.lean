module

public import TauCeti.SetTheory.Cardinal.AlephOne
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Logic.Equiv.Finset

/-! # Compact separation using finite maps with changing witnesses -/

@[expose] public section

namespace VCSimpler.FO

open Cardinal Ordinal Set

theorem stabilize_matches {D : Type*} [Countable D] (J : Ordinal.{0} → Set D)
    (decreasing : ∀ α β, α ≤ β → β < ω₁ → J β ⊆ J α) :
    ∃ α < ω₁, J α = J (Order.succ α) := by
  classical
  by_contra! fail
  have lose (α : Set.Iio (ω₁ : Ordinal.{0})) : ∃ x, x ∈ J α ∧ x ∉ J (Order.succ α.val) := by
    by_contra! no
    exact fail α α.property (Subset.antisymm (fun _ h => no _ h)
      (decreasing _ _ (Order.le_succ _) ((isSuccLimit_omega 1).succ_lt α.property)))
  choose x hx lost using lose
  have inj : Function.Injective x := by
    have sep {i j : Set.Iio (ω₁ : Ordinal.{0})} (h : i < j) : x i ≠ x j := by
      intro e
      exact lost i (e.symm ▸ decreasing _ _ (Order.succ_le_of_lt h) j.property (hx j))
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => sep h e.symm) (le_of_not_gt fun h => sep h e)
  have := inj.countable
  obtain ⟨β,hb,l⟩ := (Set.countable_univ (α := Set.Iio (ω₁ : Ordinal.{0}))).exists_lt_omega_one_forall_lt
    (r := Subtype.val) (fun i _ => i.property)
  exact (lt_irrefl β) (l ⟨β,hb⟩ (mem_univ _))

abbrev MapGraph := Finset (ℕ × ℕ)

/-- The graph has a unique image and a unique preimage where defined. -/
def Partial (f : MapGraph) : Prop :=
  ∀ a b c d, (a,b) ∈ f → (c,d) ∈ f → (a = c ↔ b = d)

/-- Take X to be the compact product of the two families and agree f
to be the pairs that agree on all atomic coordinates across f. Only
atomic agreement has to be closed. -/
theorem compact_match {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (agree : MapGraph → Set X) (closed : ∀ f, IsClosed (agree f))
    (anti : Antitone agree) (J : Ordinal.{0} → Set MapGraph)
    (decreasing : ∀ α β, α ≤ β → β < ω₁ → J β ⊆ J α)
    (start : ∀ α < ω₁, ∅ ∈ J α)
    (valid : ∀ α < ω₁, ∀ f ∈ J α, Partial f ∧ (agree f).Nonempty)
    (forth : ∀ α < ω₁, ∀ f ∈ J (Order.succ α), ∀ a : ℕ,
      ∃ g ∈ J α, f ⊆ g ∧ ∃ b, (a,b) ∈ g)
    (back : ∀ α < ω₁, ∀ f ∈ J (Order.succ α), ∀ b : ℕ,
      ∃ g ∈ J α, f ⊆ g ∧ ∃ a, (a,b) ∈ g) :
    ∃ (x : X) (e : ℕ ≃ ℕ), ∀ f : MapGraph, (∀ p ∈ f, e p.1 = p.2) → x ∈ agree f := by
  classical
  obtain ⟨α,ha,eq⟩ := stabilize_matches J decreasing
  have step (i : ℕ) (f : J α) : ∃ g : J α, f.val ⊆ g.val ∧
      (∃ b, (i,b) ∈ g.val) ∧ (∃ a, (a,i) ∈ g.val) := by
    obtain ⟨g,hg,fg,b,hb⟩ := forth α ha f (eq ▸ f.property) i
    obtain ⟨h,hh,gh,a,hat⟩ := back α ha g (eq ▸ hg) i
    exact ⟨⟨h,hh⟩,fg.trans gh,⟨b,gh hb⟩,a,hat⟩
  choose nxt hn src dst using step
  let s : ℕ → J α := Nat.rec ⟨∅,start α ha⟩ nxt
  let F (n : ℕ) := (s n).val
  have inc : Monotone F := monotone_nat_of_le_succ fun n => hn n (s n)
  have left (i : ℕ) : ∃ b, (i,b) ∈ F (i+1) := src i (s i)
  choose E hE using left
  have mem (i b n : ℕ) (h : (i,b) ∈ F n) : E i = b := by
    let m := max (i+1) n
    have ok := (valid α ha _ (s m).property).1
    exact (ok i _ i _ (inc (le_max_left ..) (hE i)) (inc (le_max_right ..) h)).mp rfl
  have bij : Function.Bijective E := by
    constructor
    · intro i j he
      have ok := (valid α ha _ (s (max (i+1) (j+1))).property).1
      exact (ok i _ j _ (inc (le_max_left ..) (hE i)) (inc (le_max_right ..) (hE j))).mpr he
    · intro i
      obtain ⟨a,hat⟩ := dst i (s i)
      exact ⟨a,mem a i (i+1) hat⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => agree (F i)) (fun i => anti (inc (Nat.le_succ i)))
    (fun i => (valid α ha _ (s i).property).2) (closed _).isCompact (fun i => closed _)
  refine ⟨x,Equiv.ofBijective E bij,?_⟩
  intro f hf
  let m := f.sup fun p => p.1 + 1
  apply anti (show f ⊆ F m from ?_) (Set.mem_iInter.mp hx m)
  rintro ⟨a,b⟩ h
  have eq' : E a = b := hf _ h
  rw [← eq']
  exact inc (show a+1 ≤ m from Finset.le_sup (f := fun p : ℕ × ℕ => p.1+1) h) (hE a)

end VCSimpler.FO
