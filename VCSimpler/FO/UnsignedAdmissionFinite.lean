module

public import VCSimpler.FO.UnsignedAdmission
public import VCSimpler.FO.AuxiliaryTables
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

/-! # Finite search for unsigned admissibility

The propositional part predicate in Data need not come with a decision
procedure. Use Boolean flags and bounded numbers for the smaller tables
searched by the recursion. On the input only part membership is needed.
-/

@[expose] public section

namespace VCSimpler.FO.UnsignedCode

open Finset

namespace AdmissionSearch

variable {m n : ℕ}

/-- The semantic domain of all recursive calls is finite by finiteData. -/
theorem finite_smaller (n : ℕ) : Finite (Σ m : Fin n, Data (Fin m.val)) := inferInstance

abbrev Raw (n : ℕ) :=
  (Finset (Fin n) → Bool) × (Finset (Fin n) → Fin (n+1)) ×
    (Finset (Fin n) → Fin n → Fin (n+1))

def Valid (c : Raw n) : Prop :=
  (c.2.1 ∅).val = 0 ∧ (∀ B, (c.2.1 B).val ≤ B.card) ∧
  (∀ B x, x ∈ B → 0 < (c.2.2 B x).val) ∧
  (∀ B x, x ∈ B → (c.2.2 B x).val ≤ (c.2.1 B).val) ∧
  ∀ B x, x ∉ B → (c.2.2 B x).val = 0

instance : DecidablePred (Valid (n := n)) := fun c => by unfold Valid; infer_instance

abbrev Table (n : ℕ) := {c : Raw n // Valid c}

def decode (c : Table n) : Data (Fin n) where
  part B := c.val.1 B = true
  grade B := (c.val.2.1 B).val
  row B x := (c.val.2.2 B x).val
  empty := c.property.1
  bound := c.property.2.1
  positive := c.property.2.2.1 _ _
  le := c.property.2.2.2.1 _ _
  outside := c.property.2.2.2.2 _ _

instance (c : Table n) : DecidablePred (decode c).part :=
  fun B => inferInstanceAs (Decidable (c.val.1 B = true))

def encode (p : Data (Fin n)) [DecidablePred p.part] : Table n := by
  have g (B) : p.grade B < n+1 :=
    Nat.lt_succ_of_le ((p.bound B).trans (by simpa using card_le_univ B))
  have r (B x) : p.row B x < n+1 := by
    by_cases h : x ∈ B
    · exact (p.le h).trans_lt (g B)
    · rw [p.outside h]; exact Nat.zero_lt_succ _
  exact ⟨(fun B => decide (p.part B), fun B => ⟨_, g B⟩, fun B x => ⟨_, r B x⟩),
    p.empty, p.bound, fun _ _ => p.positive, fun _ _ => p.le, fun _ _ => p.outside⟩

@[simp] theorem decode_encode (p : Data (Fin n)) [DecidablePred p.part] :
    decode (encode p) = p := by
  have hp : (decode (encode p)).part = p.part := funext fun B => propext (decide_eq_true_iff (p := p.part B))
  have hg : (decode (encode p)).grade = p.grade := rfl
  have hr : (decode (encode p)).row = p.row := rfl
  generalize decode (encode p) = q at hp hg hr ⊢
  cases p
  cases q
  dsimp only at hp hg hr
  cases hp; cases hg; cases hr
  rfl

theorem decode_surjective (n : ℕ) : Function.Surjective (decode (n := n)) := by
  classical
  exact fun p => ⟨encode p, decode_encode p⟩

/-- Enumerate maps by filtering functions for injectivity and the four
embedding tests. The default Fintype for function embeddings uses choice. -/
def Preserves (p : Data (Fin m)) (q : Data (Fin n)) (f : Fin m ↪ Fin n) : Prop :=
  q.part (univ.map f) ∧ (∀ B, p.part B ↔ q.part (B.map f)) ∧
    (∀ B, q.grade (B.map f) = p.grade B) ∧ ∀ B x, q.row (B.map f) (f x) = p.row B x

instance (p : Data (Fin m)) (q : Data (Fin n)) [DecidablePred p.part] [DecidablePred q.part] :
    DecidablePred (Preserves p q) := fun _ => by unfold Preserves; infer_instance

@[instance_reducible] def embeddings (p : Data (Fin m)) (q : Data (Fin n)) [DecidablePred p.part]
    [DecidablePred q.part] : Fintype (Embedding p q) := by
  letI : Fintype (Fin m ↪ Fin n) :=
    Fintype.ofEquiv _ (Equiv.subtypeInjectiveEquivEmbedding (Fin m) (Fin n))
  exact Fintype.ofEquiv {f : Fin m ↪ Fin n // Preserves p q f}
    ⟨fun f => ⟨f.val, f.property.1, f.property.2.1, f.property.2.2.1, f.property.2.2.2⟩,
     fun e => ⟨e.toEmbedding, e.image_part, e.part, e.grade, e.row⟩,
     fun _ => rfl, fun _ => rfl⟩

attribute [local instance] embeddings

variable (p : Data (Fin n))

/-- Only steps through the ambient grade can have a nonempty source. -/
def RowTest (B A : Finset (Fin n)) : Prop :=
  let j := p.grade (B ∩ A)
  let r := fun t => p.cuts B t ∩ A
  ((∀ t : Fin (j+1), r t = p.cuts (B ∩ A) t) ∨
    (∀ t : Fin (j+1), r t = B ∩ A)) ∧
  Unsigned.Change p.part p.grade (B ∩ A) (r j) ∧
  ∀ t : Fin (p.grade B + 1), j ≤ t.val → Unsigned.Change p.part p.grade (r t) (r (t.val+1))

theorem cuts_above (B : Finset (Fin n)) {t : ℕ} (gt : p.grade B < t) : p.cuts B t = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨h, le⟩ := mem_filter.mp hx
  exact gt.not_ge (le.trans (p.le h))

theorem rowTest_iff (B A : Finset (Fin n)) :
    RowTest p B A ↔ Unsigned.Legal p.part p.grade p.cuts (B ∩ A) (fun t => p.cuts B t ∩ A) := by
  constructor
  · rintro ⟨cap, start, step⟩
    refine ⟨fun t ht => by rw [p.cuts_low B ht],
      fun t => inter_subset_inter_right (p.cuts_nested B t), ?_, start, ?_⟩
    · rcases cap with h | h
      · exact Or.inl fun t ht => h ⟨t, Nat.lt_succ_of_le ht⟩
      · exact Or.inr fun t ht => h ⟨t, Nat.lt_succ_of_le ht⟩
    · intro t ht
      by_cases bound : t ≤ p.grade B
      · exact step ⟨t, Nat.lt_succ_of_le bound⟩ ht
      · rw [cuts_above p B (show p.grade B < t by omega),
          cuts_above p B (show p.grade B < t+1 by omega)]
        exact Unsigned.Change.refl _
  · intro h
    refine ⟨?_, h.start, fun t => h.step t.val⟩
    rcases h.cap with c | c
    · exact Or.inl fun t => c _ (Nat.le_of_lt_succ t.isLt)
    · exact Or.inr fun t => c _ (Nat.le_of_lt_succ t.isLt)

def LawTest : Prop :=
  p.part ∅ ∧ p.part univ ∧ (∀ x, p.part {x}) ∧ Unsigned.InterClosed p.part ∧
  (∀ B A, p.part A → p.grade (B ∩ A) ≤ p.grade B) ∧
  (∀ B A, p.part A → RowTest p B A) ∧
  (∀ B A, p.part A → p.grade (B ∩ A) = p.grade B →
    ∀ x ∈ B ∩ A, p.row B x = p.row (B ∩ A) x) ∧
  ∀ B A, p.part A → Unsigned.Lifts p.part p.grade B A

theorem lawTest_iff : LawTest p ↔ Laws p := by
  simp only [LawTest, rowTest_iff]
  exact ⟨fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩,
    fun h => ⟨h.empty,h.whole,h.single,h.inter,h.mono,h.legal,h.agree,h.lifts⟩⟩

section
variable [DecidablePred p.part]

local instance decChange (B W) : Decidable (Unsigned.Change p.part p.grade B W) := by
  unfold Unsigned.Change
  infer_instance

local instance decLifts (B A) : Decidable (Unsigned.Lifts p.part p.grade B A) := by
  unfold Unsigned.Lifts
  infer_instance

local instance decRow (B A) : Decidable (RowTest p B A) := by
  unfold RowTest
  dsimp only
  infer_instance

instance : Decidable (LawTest p) := by
  unfold LawTest Unsigned.InterClosed
  infer_instance

end

/-- One layer of the search. All size variables lie in Fin n, including
the root size since the root is contained in a proper subblock. -/
def Step (prev : ∀ m : Fin n, Table m.val → Bool) : Prop :=
  LawTest p ∧
  (∀ m : Fin n, ∀ q : Table m.val, ∀ _ : Embedding (decode q) p, prev m q = true) ∧
  ∀ E : Finset (Fin n), p.part E → E.card < n →
    ∀ a : Fin n, ∀ A : Table a.val, ∀ i : Embedding (decode A) p, i.range ⊆ E →
    ∀ d : Fin n, d.val < E.card → ∀ D : Table d.val, prev d D = true →
    ∀ j : Embedding (decode A) (decode D), (decode D).grade univ = (decode A).grade univ →
      ∃ f : Embedding (decode D) p, ∀ x, f (j x) = i x

set_option synthInstance.maxSize 1024 in
instance [DecidablePred p.part] (prev : ∀ m : Fin n, Table m.val → Bool) :
    Decidable (Step p prev) := by
  unfold Step
  infer_instance

theorem step_iff (prev : ∀ m : Fin n, Table m.val → Bool)
    (ih : ∀ m c, prev m c = true ↔ Admissible (decode c)) :
    Step p prev ↔ Admissible p := by
  constructor
  · rintro ⟨laws, subs, requests⟩
    refine admissible_iff.mpr ⟨(lawTest_iff p).mp laws, ?_, ?_⟩
    · intro m lt q
      obtain ⟨c, rfl⟩ := decode_surjective m q
      exact fun e => (ih ⟨m, lt⟩ c).mp (subs ⟨m, lt⟩ c e)
    · intro E part lt a le A
      obtain ⟨c, rfl⟩ := decode_surjective a A
      intro i sub d small D
      obtain ⟨b, rfl⟩ := decode_surjective d D
      intro adm
      exact requests E part lt ⟨a, le.trans_lt lt⟩ c i sub ⟨d, small.trans lt⟩ small b
        ((ih ⟨d, small.trans lt⟩ b).mpr adm)
  · intro h
    refine ⟨(lawTest_iff p).mpr h.laws,
      fun m c e => (ih m c).mpr (h.subblock e m.isLt), ?_⟩
    intro E part lt a A i sub d small D adm j same
    exact h.copy part lt i sub small ((ih d D).mp adm) j same

end AdmissionSearch

open AdmissionSearch

/-- Executable exhaustive search. The recursive lookup only receives sizes
strictly smaller than the current carrier. -/
def checkAdmission {n : ℕ} (p : Data (Fin n)) [DecidablePred p.part] : Bool :=
  decide (Step p fun m c => checkAdmission (n := m.val) (decode c))
termination_by n
decreasing_by exact m.isLt

theorem checkAdmission_iff {n : ℕ} (p : Data (Fin n)) [DecidablePred p.part] :
    checkAdmission p = true ↔ Admissible p := by
  rw [checkAdmission, decide_eq_true_iff]
  exact step_iff p _ (fun m c => checkAdmission_iff (n := m.val) (decode c))
termination_by n
decreasing_by exact m.isLt

instance decidableAdmissible {n : ℕ} (p : Data (Fin n)) [DecidablePred p.part] :
    Decidable (Admissible p) :=
  decidable_of_iff (checkAdmission p = true) (checkAdmission_iff p)

namespace AdmissionSearch

/-- The finite list of admissible tables available for indexing a level. -/
def admittedTables (n : ℕ) : Finset (Table n) :=
  univ.filter fun c => checkAdmission (decode c) = true

@[simp] theorem mem_admittedTables {n : ℕ} (c : Table n) :
    c ∈ admittedTables n ↔ Admissible (decode c) := by
  simp [admittedTables, checkAdmission_iff]

/-- Exhaustiveness applies even when no decision procedure for the input
part predicate has been supplied. -/
theorem admissible_iff_mem {n : ℕ} (p : Data (Fin n)) :
    Admissible p ↔ ∃ c ∈ admittedTables n, decode c = p := by
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := decode_surjective n p
    exact ⟨c, (mem_admittedTables c).mpr h, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact (mem_admittedTables c).mp hc

end AdmissionSearch

end VCSimpler.FO.UnsignedCode
