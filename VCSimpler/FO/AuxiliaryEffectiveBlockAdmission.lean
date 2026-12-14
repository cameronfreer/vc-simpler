module

public import VCSimpler.FO.AuxiliaryEffectiveBlockStep

/-! # Primitive recursive admissibility of finite unsigned blocks

The recursion appends a complete list of successful candidates at each
size. The final test accepts arbitrary input lengths and rejects invalid
numerical data. The finite list at a given size is exhaustive for S3.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveBlock

open UnsignedCode Finset Primrec
open EffectiveDiagram (tuples mem_tuples primrec_tuples)

variable {n m : ℕ} {α β : Type} [Primcodable α] [Primcodable β]

section Decision

set_option synthInstance.maxSize 4096

local instance (l : List α) (P : α → Prop) [DecidablePred P] :
    Decidable (every l P) := by unfold every; infer_instance

local instance (l : List α) (P : α → Prop) [DecidablePred P] :
    Decidable (anyOf l P) := by unfold anyOf; infer_instance

local instance (c : Code) (b : ℕ) :
    Decidable (part c b) := by
  unfold part
  infer_instance

local instance (a : ℕ) (b : ℕ) :
    Decidable (Sub a b) := by
  unfold Sub
  infer_instance

local instance (n : ℕ) (c : Code) :
    Decidable (Valid n c) := by
  unfold Valid
  infer_instance

local instance (n : ℕ) (c : Code) (b : ℕ) (w : ℕ) :
    Decidable (Reduces n c b w) := by
  unfold Reduces
  infer_instance

local instance (n : ℕ) (c : Code) (b : ℕ) (a : ℕ) :
    Decidable (RowTest n c b a) := by
  unfold RowTest
  dsimp only
  infer_instance

local instance (n : ℕ) (c : Code) (b : ℕ) (a : ℕ) :
    Decidable (LiftTest n c b a) := by
  unfold LiftTest
  infer_instance

local instance (n : ℕ) (c : Code) :
    Decidable (LawTest n c) := by
  unfold LawTest
  infer_instance

local instance (m : ℕ) (c : Code) (d : Code) (l : Code) :
    Decidable (EmbTest m c d l) := by
  unfold EmbTest
  infer_instance

local instance (m : ℕ) (P : Code → Prop) [DecidablePred P] :
    Decidable (allTables m P) := by
  unfold allTables
  infer_instance

local instance (m : ℕ) (n : ℕ) (c : Code) (d : Code) (P : Code → Prop) [DecidablePred P] :
    Decidable (allEmb m n c d P) := by
  unfold allEmb
  infer_instance

local instance (m : ℕ) (n : ℕ) (c : Code) (d : Code) (P : Code → Prop) [DecidablePred P] :
    Decidable (someEmb m n c d P) := by
  unfold someEmb
  infer_instance

local instance (n : ℕ) (c : Code) (prev : History) :
    Decidable (Hereditary n c prev) := by
  unfold Hereditary
  infer_instance

local instance (n : ℕ) (c : Code) (prev : History) :
    Decidable (Copies n c prev) := by
  unfold Copies
  infer_instance

local instance (n : ℕ) (c : Code) (prev : History) :
    Decidable (Step n c prev) := by
  unfold Step
  infer_instance

/-- One executable layer, including the numeric validity check. -/
def accept (n : ℕ) (prev : History) (c : Code) : Bool :=
  decide (Valid n c ∧ Step n c prev)

theorem accept_iff (n : ℕ) (prev : History) (c : Code) :
    accept n prev c = true ↔ Valid n c ∧ Step n c prev := decide_eq_true_iff

theorem primrec_accept : Primrec (fun x : ℕ × History × Code => accept x.1 x.2.1 x.2.2) :=
  ((primrec_valid.comp fst (snd.comp snd)).and
    (primrec_step.comp (fst.pair ((snd.comp snd).pair (fst.comp snd))))).decide

end Decision

def passing (n : ℕ) (prev : History) := (candidates n).filter (accept n prev)

def grow (n : ℕ) (prev : History) : History :=
  prev ++ (passing n prev).map (fun c => (n,c))

def history : ℕ → History
  | 0 => []
  | n+1 => grow n (history n)

theorem primrec_passing : Primrec₂ passing := by
  have h : PrimrecRel (fun c (x : ℕ × History) => accept x.1 x.2 c = true) :=
    (Primrec.eq.comp (primrec_accept.comp
      ((fst.comp snd).pair ((snd.comp snd).pair fst))) (const true)).primrecRel
  apply (h.listFilter.comp (primrec_candidates.comp fst) Primrec.id).to₂.of_eq
  intro n prev
  simp [passing]

theorem primrec_grow : Primrec₂ grow :=
  (list_append.comp snd (list_map (primrec_passing.comp fst snd)
    ((fst.comp fst).pair snd).to₂)).to₂

theorem primrec_history : Primrec history := by
  apply (nat_rec₁ [] primrec_grow).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (grow n) ih

theorem history_lt {m : ℕ} {c : Code} (h : (m,c) ∈ history n) : m < n := by
  induction n with
  | zero => simp [history] at h
  | succ n ih =>
    rw [history, grow, List.mem_append, List.mem_map] at h
    rcases h with old | ⟨b,_,eq⟩
    · exact Nat.lt_succ_of_lt (ih old)
    · cases eq
      exact Nat.lt_succ_self _

theorem history_correct (n : ℕ) : Correct n (history n) := by
  induction n with
  | zero => intro m lt; omega
  | succ n ih =>
    intro m lt c hm p hp
    rw [history, grow, List.mem_append, List.mem_map]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with small | rfl
    · simp only [Prod.mk.injEq, small.ne', false_and, and_false, exists_false, or_false]
      exact ih _ small _ hm _ hp
    · have absent : (m,c) ∉ history m := fun h => (Nat.lt_irrefl m) (history_lt h)
      have valid := (valid_iff (n := m)).mpr ⟨p,hp⟩
      simp [absent,passing,hm,accept_iff,valid,step_iff hp ih]

/-- Uniform test on arbitrary numerical tables, including noncanonical codes. -/
def check (n : ℕ) (c : Code) : Bool := accept n (history n) c

theorem primrec_check : Primrec₂ check :=
  (primrec_accept.comp (fst.pair ((primrec_history.comp fst).pair snd))).to₂

theorem check_iff {c : Code} {p : Data (Fin n)} (h : Represents c p) :
    check n c = true ↔ Admissible p := by
  rw [check, accept_iff, step_iff h (history_correct n), and_iff_right (valid_iff.mpr ⟨p,h⟩)]

def Admitted (n : ℕ) (c : Code) : Prop :=
  ∃ p : Data (Fin n), Represents c p ∧ Admissible p

theorem check_iff_admitted (n : ℕ) (c : Code) : check n c = true ↔ Admitted n c := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := valid_iff.mp ((accept_iff _ _ _).mp h).1
    exact ⟨p,hp,(check_iff hp).mp h⟩
  · rintro ⟨p,hp,adm⟩
    exact (check_iff hp).mpr adm

theorem primrec_admitted : PrimrecRel Admitted :=
  (Primrec.eq.comp primrec_check (const true)).primrecRel.of_eq check_iff_admitted

/-- The bounded menu used when searching for an S3 witness. -/
def blocks (n : ℕ) := passing n (history n)

theorem primrec_blocks : Primrec blocks := primrec_passing.comp Primrec.id primrec_history

theorem mem_blocks {c : Code} : c ∈ blocks n ↔ c ∈ candidates n ∧ Admitted n c := by
  rw [blocks, passing, List.mem_filter, ← check_iff_admitted]
  rfl

theorem admissible_iff_mem_blocks (p : Data (Fin n)) :
    Admissible p ↔ ∃ c ∈ blocks n, Represents c p := by
  constructor
  · intro h
    obtain ⟨c,hc,hp⟩ := exists_code p
    exact ⟨c,mem_blocks.mpr ⟨hc,p,hp,h⟩,hp⟩
  · rintro ⟨c,hc,hp⟩
    exact (check_iff hp).mp ((check_iff_admitted _ _).mpr (mem_blocks.mp hc).2)

end VCSimpler.FO.Auxiliary.EffectiveBlock
