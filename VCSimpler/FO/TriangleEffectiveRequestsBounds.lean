module

public import VCSimpler.FO.TriangleEffectiveRequestsEnumeration

/-! # Bounded recognition of T3 sentence codes -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveRequests

open FirstOrder FirstOrder.Language HubFormulas TauCeti
open scoped EffectiveSearch.Graph
open EffectiveTests
open EffectiveSearch (axiomCodes)
open Primrec (fst snd const)

/-- Only the low n bits of each mask can affect the request. -/
def normalize (p : Input) : Input := (p.1, p.2.1 % 2^p.1, p.2.2 % 2^p.1)

theorem prim_normalize : Primrec normalize :=
  fst.pair ((Primrec.nat_mod.comp (fst.comp snd) (Primrec.nat_pow.comp (const 2) fst)).pair
    (Primrec.nat_mod.comp (snd.comp snd) (Primrec.nat_pow.comp (const 2) fst)))

theorem row_mod (n r : ℕ) : row (n := n) (r % 2^n) = row r := by
  ext i
  simp [row, Nat.testBit_mod_two_pow]

theorem Compiles.normalized {f : Input → ℕ} (h : Compiles f) : Compiles (f ∘ normalize) := by
  intro n r s
  obtain ⟨σ,e,k⟩ := h n (r % 2^n) (s % 2^n)
  rw [row_mod,row_mod] at k
  exact ⟨σ,e,k⟩

/-- Each universal quantifier adds a letter to the encoded list. The second
component grows even while the number of free slots decreases. -/
theorem prefix_bound (n x : ℕ) : n ≤ FormulaCode.all^[n] x := by
  suffices h : n ≤ (FormulaCode.all^[n] x).unpair.2 from h.trans (Nat.unpair_right_le _)
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Function.iterate_succ_apply', FormulaCode.all_def, Nat.unpair_pair,
      Encodable.encode_list_cons, Denumerable.encode_ofNat]
    exact Nat.succ_le_succ (ih.trans (Nat.right_le_pair ..))

private theorem existsBelow {α : Type} [Primcodable α] {b : α → ℕ} {P : α → ℕ → Prop}
    (hb : Primrec b) (hp : PrimrecPred fun x : ℕ × α => P x.2 x.1) :
    PrimrecPred fun a => ∃ i < b a, P a i :=
  (hp.primrecRel.exists_mem_list.comp (Primrec.list_range.comp hb) Primrec.id).of_eq
    fun a => by simp only [List.mem_range, id_eq]

/-- Search a bounded list length and then two bounded masks. -/
theorem prim_range {f : Input → ℕ} (hf : Primrec f) (bound : ∀ p, p.1 < f p) :
    PrimrecPred (· ∈ Set.range (f ∘ normalize)) := by
  have h : PrimrecPred fun x : ℕ => ∃ n < x, ∃ r < 2^n, ∃ s < 2^n, f (n,r,s) = x := by
    apply existsBelow Primrec.id
    apply existsBelow (Primrec.nat_pow.comp (const 2) fst)
    apply existsBelow (Primrec.nat_pow.comp (const 2) (fst.comp snd))
    exact Primrec.eq.comp
      (hf.comp ((fst.comp (snd.comp snd)).pair ((fst.comp snd).pair fst)))
      (snd.comp (snd.comp snd))
  apply h.of_eq
  intro x
  constructor
  · rintro ⟨n,_,r,hr,s,hs,rfl⟩
    exact ⟨(n,r,s),by simp [normalize, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs]⟩
  · rintro ⟨p,rfl⟩
    have pos : 0 < 2^p.1 := by positivity
    exact ⟨p.1,bound (normalize p),_,Nat.mod_lt p.2.1 pos,_,Nat.mod_lt p.2.2 pos,rfl⟩


end VCSimpler.FO.TriangleGraph.EffectiveRequests
