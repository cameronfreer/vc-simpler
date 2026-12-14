module

public import VCSimpler.FO.TableCode

/-! # Recovering the thinning order from signed rows -/

@[expose] public section

namespace VCSimpler.FO.Signed

open Finset
attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

variable {X : Type} [DecidableEq X]

/-- A sign table can be used on one side of a join, in a larger ambient set. -/
structure Signs (X : Type) [DecidableEq X] where
  part : Finset X → Prop
  inter {A D} : part A → part D → part (A ∩ D)
  pos : Finset X → Finset X
  sub (B) : pos B ⊆ B
  live {B} : B.Nonempty → (pos B).Nonempty

namespace Signs

variable (p : Signs X) {A B W R : Finset X}

def Based (B A : Finset X) := p.pos B ⊆ A

/-- Each part whose positive entries survive must keep its entire trace. -/
def Change (B W : Finset X) :=
  W ⊆ B ∧ ∀ A, p.part A → p.pos (B ∩ A) ⊆ W → B ∩ A ⊆ W

theorem refl (B) : p.Change B B :=
  ⟨Subset.refl _, fun _ _ _ => inter_subset_left⟩

theorem trans (h : p.Change B W) (g : p.Change W R) : p.Change B R := by
  refine ⟨g.1.trans h.1, fun A a sub => ?_⟩
  have eq : W ∩ A = B ∩ A := Finset.Subset.antisymm
    (inter_subset_inter_right h.1) (subset_inter (h.2 _ a (sub.trans g.1)) inter_subset_right)
  rw [← eq] at sub ⊢
  exact g.2 A a sub

theorem trace (a : p.part A) (h : p.Change B W) : p.Change (B ∩ A) (W ∩ A) := by
  refine ⟨inter_subset_inter_right h.1, fun D d sub => ?_⟩
  rw [inter_assoc] at sub ⊢
  exact subset_inter (h.2 _ (p.inter a d) (sub.trans inter_subset_left))
    (inter_subset_right.trans inter_subset_left)

theorem empty (B) : p.Change B ∅ := by
  refine ⟨empty_subset _, fun A _ sub x hx => ?_⟩
  obtain ⟨y,hy⟩ := p.live ⟨x,hx⟩
  exact (notMem_empty _ (sub hy)).elim

/-- Forgetting parts can only permit more changes. -/
theorem forget {q : Signs X} (parts : ∀ A, q.part A → p.part A)
    (same : q.pos = p.pos) (h : p.Change B W) : q.Change B W :=
  ⟨h.1, fun A a sub => h.2 A (parts A a) (same ▸ sub)⟩

@[instance_reducible] def order : PartialOrder (Finset X) where
  le W B := p.Change B W
  lt W B := p.Change B W ∧ ¬ p.Change W B
  le_refl := p.refl
  le_trans _ _ _ h g := p.trans g h
  le_antisymm _ _ h g := Finset.Subset.antisymm h.1 g.1

end Signs

variable [Fintype X]

structure Block (X : Type) [DecidableEq X] [Fintype X] extends Signs X where
  empty_part : part ∅
  whole : part univ
  single (x) : part {x}
  mag : Finset X → X → ℕ
  positive {B x} : x ∈ B → 0 < mag B x
  bounded {B x} : x ∈ B → mag B x ≤ B.card
  outside {B x} : x ∉ B → mag B x = 0

namespace Block

variable (p : Block X) {B A : Finset X}

def tables : Tables X where
  closed := p.part
  empty_closed := p.empty_part
  univ_closed := p.whole
  singleton_closed := p.single
  inter_closed := p.inter
  binary _ _ := by simp
  order := p.order
  row := p.mag
  row_pos := p.positive
  row_outside := p.outside

structure Legal : Prop where
  lift {V R B} : p.part V → p.Change (B ∩ V) R →
    ∃ W, p.Change B W ∧ W ∩ V = R ∧ p.Based W V
  row {V B} : p.part V → p.tables.Lawful (B ∩ V) (fun x => (p.mag B x : ℕ∞))
  keep {V B} : p.part V → p.Based B V →
    p.tables.grade (B ∩ V) = p.tables.grade B ∧
    (∀ x ∈ B ∩ V, p.mag B x = p.mag (B ∩ V) x) ∧ p.pos (B ∩ V) = p.pos B

theorem fixes (h : p.Based B A) : p.tables.MinimalOver B A := by
  intro W hw same
  change p.Change B W at hw
  have keep : p.pos B ⊆ W :=
    (subset_inter (p.sub B) h).trans (same ▸ inter_subset_left (s₁ := W) (s₂ := A))
  have all := hw.2 univ p.whole
  rw [inter_univ] at all
  exact Finset.Subset.antisymm hw.1 (all keep)

variable {p}

theorem Legal.based_iff (h : p.Legal) (a : p.part A) :
    p.Based B A ↔ p.tables.MinimalOver B A := by
  refine ⟨p.fixes, fun m => ?_⟩
  obtain ⟨W,hw,eq,base⟩ := h.lift a (p.refl (B ∩ A))
  exact m W hw eq ▸ base

theorem Legal.weak (h : p.Legal) : p.tables.WeakLegal where
  row_bound := p.bounded
  subset_of_thin hw := hw.1
  empty_thin := p.empty
  trace a hw := p.trace a hw
  lift a hr := by
    obtain ⟨W,hw,eq,_⟩ := h.lift a hr
    exact ⟨W,hw,eq⟩
  row_lawful := h.row
  minimal a m := by
    obtain ⟨grade,row,_⟩ := h.keep a ((h.based_iff a).mpr m)
    exact ⟨grade,row⟩

theorem Legal.lift_based (h : p.Legal) (a : p.part A) (base : p.Based B A)
    {r : X → ℕ∞} (hr : p.tables.Lawful (B ∩ A) r) :
    ∃ v, p.tables.Lawful B v ∧ (∀ x ∈ B ∩ A, v x = r x) ∧
      p.Based (Tables.threshold B v ⊤) A := by
  obtain ⟨v,law,agree,stay⟩ := h.weak.lift_on_minimal a (p.fixes base) hr
  exact ⟨v,law,agree,(h.based_iff a).mpr stay⟩

theorem Legal.factor (h : p.Legal) {C} (ha : p.part A) (hc : p.part C) (sub : A ⊆ C) :
    p.Based B A ↔ p.Based B C ∧ p.Based (B ∩ C) A := by
  rw [h.based_iff ha, h.based_iff hc, h.based_iff ha]
  exact h.weak.minimalOver_iff_factor hc sub

end Block

end VCSimpler.FO.Signed
