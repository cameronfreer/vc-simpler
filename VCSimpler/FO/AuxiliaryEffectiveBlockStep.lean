module

public import VCSimpler.FO.AuxiliaryEffectiveBlockEmbedding

/-! # One uniform step of the admissibility recursion

The history stores pairs of sizes and successful tables. Each test
only reads entries of strictly smaller size, including when the root
is empty or is the whole intermediate subblock.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveBlock

open UnsignedCode Finset Primrec
open EffectiveDiagram (tuples mem_tuples primrec_tuples)

variable {n m : ℕ} {α β : Type} [Primcodable α] [Primcodable β]

abbrev History := List (ℕ × Code)

def Correct (n : ℕ) (prev : History) : Prop :=
  ∀ m, m < n → ∀ c ∈ candidates m, ∀ p : Data (Fin m), Represents c p →
    ((m,c) ∈ prev ↔ Admissible p)

def allTables (m : ℕ) (P : Code → Prop) : Prop :=
  every (candidates m) fun b => Valid m b → P b

theorem allTables_iff {P : Code → Prop} {Q : Data (Fin m) → Prop}
    (h : ∀ b ∈ candidates m, ∀ p : Data (Fin m), Represents b p → (P b ↔ Q p)) :
    allTables m P ↔ ∀ p, Q p := by
  constructor
  · intro t p
    obtain ⟨b,hb,hp⟩ := exists_code p
    exact (h b hb p hp).mp (t b hb (valid_iff.mpr ⟨p,hp⟩))
  · intro t b hb hV
    obtain ⟨p,hp⟩ := valid_iff.mp hV
    exact (h b hb p hp).mpr (t p)

def Hereditary (n : ℕ) (c : Code) (prev : History) : Prop :=
  every (List.range n) fun m => allTables m fun b =>
    allEmb m n b c fun _ => (m,b) ∈ prev

def Copies (n : ℕ) (c : Code) (prev : History) : Prop :=
  every (masks n) fun e => part c e → size e < n →
    every (List.range (size e + 1)) fun a => allTables a fun r =>
      allEmb a n r c fun i => Sub (push i (full a)) e →
        every (List.range (size e)) fun d => allTables d fun b => (d,b) ∈ prev →
          allEmb a d r b fun j => grade b (full d) = grade r (full a) →
            someEmb d n b c fun f => every (List.range a) fun x =>
              atPos f (atPos j x) = atPos i x

/-- All recursive calls are replaced by finite membership tests. -/
def Step (n : ℕ) (c : Code) (prev : History) : Prop :=
  LawTest n c ∧ Hereditary n c prev ∧ Copies n c prev

variable {c : Code} {p : Data (Fin n)} {prev : History}

theorem every_lt (n : ℕ) (P : ℕ → Prop) :
    every (List.range n) P ↔ ∀ m, m < n → P m := by simp only [every,List.mem_range]

theorem every_le (n : ℕ) (P : ℕ → Prop) :
    every (List.range (n+1)) P ↔ ∀ m, m ≤ n → P m := by
  simp only [every_lt,Nat.lt_succ_iff]

theorem hereditary_iff (hc : Represents c p) (ih : Correct n prev) :
    Hereditary n c prev ↔
      ∀ m, m < n → ∀ q : Data (Fin m), Embedding q p → Admissible q := by
  rw [Hereditary, every_lt]
  refine forall_congr' fun m => imp_congr_right fun lt => allTables_iff ?_
  intro b hb q hq
  exact allEmb_iff hq hc fun _ _ _ => ih m lt b hb q hq

theorem Represents.full_grade {c : Code} {p : Data (Fin n)} (h : Represents c p) :
    grade c (full n) = p.grade univ := by rw [← mask_full, h.grade_eq]

theorem copies_iff (hc : Represents c p) (ih : Correct n prev) :
    Copies n c prev ↔
    ∀ E : Finset (Fin n), p.part E → E.card < n →
      ∀ a, a ≤ E.card → ∀ A : Data (Fin a), ∀ i : Embedding A p, i.range ⊆ E →
      ∀ d, d < E.card → ∀ D : Data (Fin d), Admissible D →
      ∀ j : Embedding A D, D.grade univ = A.grade univ →
        ∃ f : Embedding D p, ∀ x, f (j x) = i x := by
  rw [Copies,every_masks]
  refine forall_congr' fun E => ?_
  rw [hc.part_eq,size_mask,every_le]
  refine imp_congr_right fun _ => imp_congr_right fun lt => forall_congr' fun a =>
    imp_congr_right fun _ => allTables_iff ?_
  intro r _ A hr
  refine allEmb_iff hr hc ?_
  intro u i hu
  rw [hu.push_full,sub_mask,every_lt]
  refine imp_congr_right fun _ => forall_congr' fun d => imp_congr_right fun small =>
    allTables_iff ?_
  intro b hb D hd
  rw [ih d (small.trans lt) b hb D hd]
  refine imp_congr_right fun _ => allEmb_iff hr hd ?_
  intro v j hv
  rw [hd.full_grade,hr.full_grade]
  refine imp_congr_right fun _ => someEmb_iff hd hc ?_
  intro w f hw
  rw [every_range]
  refine forall_congr' fun x => ?_
  rw [hv x, hw (j.toEmbedding x), hu x, Fin.val_inj]

theorem step_iff (hc : Represents c p) (ih : Correct n prev) :
    Step n c prev ↔ Admissible p := by
  rw [Step, lawTest_iff hc, hereditary_iff hc ih, copies_iff hc ih, admissible_iff]

theorem prAllTables {m : α → ℕ} {P : α → Code → Prop} (hm : Primrec m)
    (hp : PrimrecPred fun x : Code × α => P x.2 x.1) :
    PrimrecPred fun x => allTables (m x) (P x) :=
  prEvery (primrec_candidates.comp hm) (prImp (primrec_valid.comp (hm.comp snd) fst) hp)

theorem prSeen {m : α → ℕ} {b : α → Code} {prev : α → History}
    (hm : Primrec m) (hb : Primrec b) (hp : Primrec prev) :
    PrimrecPred fun x => (m x,b x) ∈ prev x := by
  apply (Primrec.eq.exists_mem_list.comp hp (hm.pair hb)).of_eq
  intro x
  simp

theorem primrec_hereditary : PrimrecPred (fun x : ℕ × Code × History =>
    Hereditary x.1 x.2.1 x.2.2) := by
  unfold Hereditary
  with_reducible repeat' first | block_step | apply prAllTables | apply prAllEmb | apply prSeen

set_option maxHeartbeats 2500000 in
theorem primrec_copies : PrimrecPred (fun x : ℕ × Code × History =>
    Copies x.1 x.2.1 x.2.2) := by
  unfold Copies
  with_reducible repeat' first
    | block_step | apply prAllTables | apply prAllEmb | apply prSeen
    | apply prSub | apply prPush | apply prSomeEmb | apply prAtPos

theorem primrec_step : PrimrecPred (fun x : ℕ × Code × History =>
    Step x.1 x.2.1 x.2.2) :=
  (primrec_lawTest.comp fst (fst.comp snd)).and (primrec_hereditary.and primrec_copies)

end VCSimpler.FO.Auxiliary.EffectiveBlock
