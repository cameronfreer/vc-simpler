module

public import TauCeti.ModelTheory.BackAndForth.AllLevels

/-! # When one model decides a comparison class

Over each actual parameter tuple in the first model, fix an early
comparison. Each cell of one-point extensions may use its own later
cutoff. There are no hypotheses on the comparison cells in the second
model, and there is no thinness hypothesis.
-/

@[expose] public section

namespace VCSimpler.Delay

open TauCeti FirstOrder FirstOrder.Language Set

variable {L : Language} [L.IsRelational] {M N : Type*} [L.Structure M] [L.Structure N]
  {μ : Ordinal.{0}} {n : ℕ} {a : Fin n → M} {b : Fin n → N}

def BoundedCells (L : Language) [L.IsRelational] [L.Structure M] (μ : Ordinal.{0}) (a : Fin n → M) :=
  ∃ γ < μ, ∀ x : M, ∃ δ < μ, γ ≤ δ ∧ ∀ u v : M,
    BFEquiv (L := L) γ _ (Fin.snoc a x) (Fin.snoc a u) →
    BFEquiv (L := L) δ _ (Fin.snoc a u) (Fin.snoc a v) →
    BFEquiv (L := L) μ _ (Fin.snoc a u) (Fin.snoc a v)

theorem extend_at_limit (lim : Order.IsSuccLimit μ) (h : BFEquiv (L := L) μ n a b)
    (cells : BoundedCells L μ a) :
    (∀ x, ∃ y, BFEquiv (L := L) μ _ (Fin.snoc a x) (Fin.snoc b y)) ∧
    (∀ y, ∃ x, BFEquiv (L := L) μ _ (Fin.snoc a x) (Fin.snoc b y)) := by
  obtain ⟨γ,early,cell⟩ := cells
  have step (δ) (hd : δ < μ) :=
    (BFEquiv.add_one δ a b).mp (h.mono (lim.succ_lt hd).le)
  have lock (u y δ) (hd : δ < μ)
      (stable : ∀ v, BFEquiv (L := L) δ _ (Fin.snoc a u) (Fin.snoc a v) →
        BFEquiv (L := L) μ _ (Fin.snoc a u) (Fin.snoc a v))
      (m : BFEquiv (L := L) δ _ (Fin.snoc a u) (Fin.snoc b y)) :
      BFEquiv (L := L) μ _ (Fin.snoc a u) (Fin.snoc b y) := by
    apply (BFEquiv.limit lim _ _).mpr
    intro β hb
    obtain ⟨v,q⟩ := (step _ (max_lt hd hb)).2.2 y
    have eq := stable v (m.trans (q.mono (le_max_left ..)).symm)
    exact (eq.mono hb.le).trans (q.mono (le_max_right ..))
  constructor
  · intro x
    obtain ⟨δ,hd,_,p⟩ := cell x
    obtain ⟨y,e⟩ := (step _ hd).2.1 x
    exact ⟨y,lock x y δ hd (fun v => p _ v (.refl ..)) e⟩
  · intro y
    obtain ⟨x,e⟩ := (step _ early).2.2 y
    obtain ⟨δ,hd,le,p⟩ := cell x
    obtain ⟨u,m⟩ := (step _ hd).2.2 y
    exact ⟨u,lock u y δ hd (fun v => p _ v (e.trans (m.mono le).symm)) m⟩

theorem pointed_unique [Countable M] [Countable N] (lim : Order.IsSuccLimit μ)
    (cells : ∀ k (t : Fin k → M), range a ⊆ range t → BoundedCells L μ t)
    (h : BFEquiv (L := L) μ n a b) : ∃ e : M ≃[L] N, e ∘ a = b := by
  have inc {k} (t : Fin k → M) (u : M) : range t ⊆ range (Fin.snoc t u) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i.castSucc,by simp⟩
  apply bfEquiv_all_iff_exists_equiv_comp_eq.mp
  intro α
  suffices ext : ∀ k (t : Fin k → M) (w : Fin k → N), range a ⊆ range t →
      BFEquiv (L := L) μ k t w → BFEquiv (L := L) α k t w from ext _ a b (Subset.refl _) h
  induction α using Ordinal.limitRecOn with
  | zero => exact fun _ _ _ _ eq => BFEquiv.zero.mpr eq.sameAtomicType
  | add_one α ih =>
    intro k t w sub eq
    obtain ⟨forth,back⟩ := extend_at_limit lim eq (cells k t sub)
    apply (BFEquiv.add_one α t w).mpr
    refine ⟨ih _ t w sub eq,fun x => ?_,fun y => ?_⟩
    · obtain ⟨y,e⟩ := forth x
      exact ⟨y,ih _ _ _ (sub.trans (inc t x)) e⟩
    · obtain ⟨x,e⟩ := back y
      exact ⟨x,ih _ _ _ (sub.trans (inc t x)) e⟩
  | limit α ha ih =>
    intro k t w sub eq
    exact (BFEquiv.limit ha _ _).mpr fun β hb => ih β hb k t w sub eq

end VCSimpler.Delay
