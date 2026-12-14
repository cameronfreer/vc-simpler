module

public import VCSimpler.FO.ColourGeneric
public import VCSimpler.FO.OrderCoding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-! # Finite use of the input order in the marked colouring -/

@[expose] public section

namespace VCSimpler.FO.ColourModels

open Colour OrderCoding Generic

variable {T : OrderCode → Tests ℕ}

/-- Only finitely many reports can involve the new point, since no
other vertex of the copy can be blank to it. -/
private theorem finite_new (ht : ∀ k v, FiniteUse (fun J => T J k v))
    (M : Diagram ℕ ℕ) (n x : ℕ) (r : ℕ → Hue)
    (hr : ∃ m, ∀ j ≥ m, r j = .blank) :
    FiniteUse fun J => NewOK (T J) (put M n x r) n := by
  classical
  intro J
  obtain ⟨m, hm⟩ := hr
  let b := max m n + 1
  let D := put M n x r
  let Q := Σ k : Fin (b + 1), Fin k.val → Fin b
  let v (q : Q) := fun i => D.owner (q.2 i)
  choose d hd using fun q : Q => ht q.1.val (v q) J
  refine ⟨Finset.univ.sup d, fun K h => ?_⟩
  have eq (k) (f : Fin k → ℕ) (hf : Copy D.colour f) (hn : n ∈ Set.range f) :
      T K k (D.owner ∘ f) = T J k (D.owner ∘ f) := by
    have lt (i) : f i < b := by
      by_contra hi
      unfold b at hi
      have ne : f i ≠ n := by omega
      exact no_cross hf ne (by simp [D, put, ne, hm (f i) (by omega)]) ⟨⟨i, rfl⟩, hn⟩
    let g (i) : Fin b := ⟨f i, lt i⟩
    have inj : Function.Injective g := fun _ _ e => hf.1 (congrArg Fin.val e)
    have le : k ≤ b := by simpa using Fintype.card_le_of_injective g inj
    let q : Q := ⟨⟨k, Nat.lt_succ_of_le le⟩, g⟩
    exact hd q K (h.mono (Finset.le_sup (f := d) (Finset.mem_univ q)))
  apply propext
  constructor
  · exact fun a k hk f hf hn => (eq k f hf hn).mp (a k hk f hf hn)
  · exact fun a k hk f hf hn => (eq k f hf hn).mpr (a k hk f hf hn)

/-- The same schedule works for every order. A finite stage first reads
the earlier diagram, then the marker, then the finitely many relevant tests. -/
theorem exists_continuous (T : OrderCode → Tests ℕ) (x : ℕ) (mark : OrderCode → ℕ → Hue)
    (ht : ∀ k v, FiniteUse (fun J => T J k v)) (hm : ∀ i, FiniteUse (fun J => mark J i)) :
    ∃ A : OrderCode → Diagram ℕ ℕ,
      (∀ J, Allowed (T J) (A J) ∧ Extension (T J) (A J) ∧
        ∀ t : ℕ, (A J).colour (3 * t + 2) (3 * t + 1) = mark J t) ∧
      (∀ i, FiniteUse fun J => (A J).owner i) ∧
      (∀ i j, FiniteUse fun J => (A J).colour i j) := by
  obtain ⟨o, rows, fin, spec⟩ := scheduled x
  let r (J : OrderCode) (n : ℕ) := rows n (mark J (n / 3))
  have fs (n : ℕ) : FiniteUse fun J => stages (T J) o (r J) n := by
    induction n with
    | zero => exact fun _ => ⟨0, fun _ _ => rfl⟩
    | succ n ih =>
      refine ih.bind (g := fun M J => step (T J) o (r J) n M) fun M => ?_
      refine (hm (n / 3)).bind
        (g := fun a J => step (T J) o (fun _ => rows n a) n M) fun a => ?_
      intro J
      obtain ⟨d, hd⟩ := finite_new ht M n (o n) (rows n a) (fin n a) J
      refine ⟨d, fun K h => ?_⟩
      classical
      exact congrArg (fun p : Prop => put M n (o n)
        (if p then rows n a else fun _ => .blank)) (hd K h)
  refine ⟨fun J => limit (T J) o (r J), ?_, ?_, ?_⟩
  · intro J
    obtain ⟨ha, he, pairs⟩ := spec (T J) (mark J)
    exact ⟨ha, he, fun t => (pairs t).2.2.1⟩
  · intro i J
    obtain ⟨d, hd⟩ := fs (i + 1) J
    exact ⟨d, fun K h => congrArg (fun M => M.owner i) (hd K h)⟩
  · intro i j J
    obtain ⟨d, hd⟩ := fs (max i j + 1) J
    exact ⟨d, fun K h => congrArg (fun M => M.colour i j) (hd K h)⟩

end VCSimpler.FO.ColourModels
