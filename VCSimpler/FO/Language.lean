module

public import VCSimpler.FO.Budget
public import VCSimpler.FO.Supports
public import Mathlib.ModelTheory.Basic
public import Mathlib.Tactic.DeriveFintype

/-! # First-order signature for a menu of blocks at each level

An edge predicate is indexed by its child level. The only arguments
naming a point are the vertices of its support. -/

@[expose] public section

namespace VCSimpler.FO.Signature

open FirstOrder Intrinsic Supports

attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

abbrev Menu := (n m : ℕ) → Tables (Fin m) → Prop

/-- The admitted system with the original profile laws. -/
def admitted : Menu := fun _ m t => ∃ b : Intrinsic.Block m 0, b.tables = t ∧ Admitted m b

abbrev Entry (F : Menu) (n m : ℕ) :=
  {t : Tables (Fin m) // F n m t ∧ ∀ S x, t.row S x ≤ n}

instance (F : Menu) (n m : ℕ) : Finite (Entry F n m) := by
  let code (e : Entry F n m) :
      (Finset (Fin m) → Prop) × (Finset (Fin m) → Finset (Fin m) → Prop) ×
        (Finset (Fin m) → Fin m → Fin (n+1)) :=
    (e.val.closed,e.val.Thin,fun S x => ⟨_,Nat.lt_succ_of_le (e.property.2 S x)⟩)
  apply Finite.of_injective code
  intro a b h
  obtain ⟨cl,ord,row⟩ := (show a.val.closed = b.val.closed ∧ a.val.Thin = b.val.Thin ∧
    (code a).2.2 = (code b).2.2 from by simpa only [code,Prod.mk.injEq] using h)
  exact Subtype.ext (Tables.ext_data (fun V => iff_of_eq (congrFun cl V))
    (fun S T => iff_of_eq (congrFun (congrFun ord S) T))
    (fun S x _ => congrArg Fin.val (congrFun (congrFun row S) x)))

inductive Base
  | order | lt | initial | root
  deriving Fintype

inductive Level
  | constant | nodes | vertices | marked | parent | similarity | weight
  deriving Fintype

def width (n : ℕ) := n * Nat.factorial n

def stock (F : Menu) : ℕ → Type
  | 0 => Base
  | n+1 => Level ⊕ ((if n = 0 then Empty else Unit) ⊕ (Σ i : Fin (n+1), Entry F (n+1) (i.val+1)))

/-- At child level n+1 only one new map is named, provided n is positive. -/
instance (F : Menu) (n : ℕ) : Finite (stock F n) := by
  cases n <;> simp only [stock]
  · infer_instance
  split <;> infer_instance

def arity (F : Menu) : (n : ℕ) → stock F n → ℕ
  | 0, Base.lt => 2
  | 0, _ => 1
  | _+1, .inl .parent => 2
  | _+1, .inl .similarity | _+1, .inl .weight => 3
  | _+1, .inl _ => 1
  | n+1, .inr (.inl _) => 1 + width n + width (n+1)
  | n+1, .inr (.inr e) => width (n+1) * (e.1.val+1)

abbrev Symbol (F : Menu) := Σ n, stock F n

def language (F : Menu) : Language where
  Functions _ := Empty
  Relations k := {r : Symbol F // arity F r.1 r.2 = k}

instance (F : Menu) : (language F).IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)
instance (F : Menu) (k : ℕ) : Countable ((language F).Relations k) :=
  inferInstanceAs (Countable {r : Symbol F // arity F r.1 r.2 = k})

theorem countable_language (F : Menu) : Countable (Σ k, (language F).Relations k) :=
  inferInstance

theorem finite_truncation (F : Menu) (h : ℕ) :
    Finite (Σ n : Fin (h+1), stock F n.val) := by infer_instance

end VCSimpler.FO.Signature
