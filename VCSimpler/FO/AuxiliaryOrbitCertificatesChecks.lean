module

public import VCSimpler.FO.AuxiliaryOrbitCertificates
public import VCSimpler.FO.AuxiliaryEffectiveLegalRecognition

/-! # Primitive recursive checks on the two finite tables -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.OrbitCertificates

open FirstOrder FirstOrder.Language EffectiveLegal EffectiveDiagram Primrec Restriction
open PrimeEffective

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem prMember {l : α → List β} {x : α → β} (hx : Primrec x) (hl : Primrec l) :
    PrimrecPred fun a => x a ∈ l a :=
  ((Primrec.eq (α := β)).exists_mem_list.comp hl hx).of_eq fun _ => by simp

theorem prGet {l : α → List ℕ} {i : α → ℕ} (hl : Primrec l) (hi : Primrec i) :
    Primrec fun a => (l a).getD (i a) 0 := (list_getD 0).comp hl hi

local macro "check_slots" : tactic => `(tactic|
  repeat' with_reducible first
    | apply prId
    | apply allSlots
    | apply someSlot
    | apply PrimrecPred.and
    | apply PrimrecPred.or
    | apply implies
    | apply prMem
    | apply pr_ord
    | apply pr_node
    | apply pr_vertex
    | apply pr_threshold
    | apply pr_parent
    | apply pr_below
    | apply pr_sim
    | apply prGet
    | apply prRange
    | apply prSucc
    | apply EffectiveLegal.left
    | apply EffectiveLegal.right
    | assumption)

def sortedAt (h : ℕ) (d : List ℕ) (T : EffectiveDiagram.Table) :=
  ∀ x ∈ d, ord T x ∨ (∃ i ∈ List.range h, node T i x) ∨ ∃ i ∈ List.range h, vertex T i x

def ready (test : Sample → Prop) (n h : ℕ) (d : List ℕ) (T : EffectiveDiagram.Table) :=
  d ∈ (List.range n).sublists' ∧ T ∈ tables h n ∧
    check test (h,d,T) ∧ sortedAt h d T

theorem pr_ready {test : Sample → Prop} (pt : PrimrecPred test)
    {n h : α → ℕ} {d : α → List ℕ} {T : α → EffectiveDiagram.Table}
    (hn : Primrec n) (hh : Primrec h) (hd : Primrec d) (ht : Primrec T) :
    PrimrecPred fun x => ready test (n x) (h x) (d x) (T x) := by
  refine (prMember hd (primrec_sublists.comp (prRange hn))).and
    ((prMember ht (primrec_tables.comp hh hn)).and
      (((primrec_basic.and pt).comp (hh.pair (hd.pair ht))).and ?_))
  unfold sortedAt
  check_slots
  all_goals first | exact ht.comp fst | exact ht.comp (fst.comp fst) | exact hh.comp fst

def compares (h m : ℕ) (d l z : List ℕ) (t : ℕ) (T : EffectiveDiagram.Table) :=
  t ∈ l ∧ (∀ i ∈ List.range (m+1), z.getD i 0 ∈ l) ∧
  threshold T (m+1) t ∧ (∀ i ∈ List.range m, parent T i (z.getD (i+1) 0) (z.getD i 0)) ∧
  (∀ x ∈ d, ord T x → below T x t) ∧
  (∀ x ∈ d, ∀ i ∈ List.range (h+1), node T i x →
    ∃ r ∈ l, sim T i x (z.getD i 0) r ∧ below T r t)

set_option maxHeartbeats 1600000 in
theorem pr_compares {h m t : α → ℕ} {d l z : α → List ℕ} {T : α → EffectiveDiagram.Table}
    (hh : Primrec h) (hm : Primrec m) (hd : Primrec d) (hl : Primrec l) (hz : Primrec z)
    (ht : Primrec t) (hT : Primrec T) :
    PrimrecPred fun x => compares (h x) (m x) (d x) (l x) (z x) (t x) (T x) := by
  unfold compares
  check_slots
  all_goals first
    | apply hT.comp
    | apply ht.comp
    | apply hl.comp
    | apply hz.comp
    | apply hh.comp
  all_goals check_slots

variable {M ι κ : Type} [lang.Structure M] {n h m t : ℕ} {e : ι ↪ Fin n} {j : κ ↪ ι}
  {d l z : List ℕ} {T : EffectiveDiagram.Table} {a : ι → M}

theorem ready_iff [Finite ι] {test : Sample → Prop} (ok : ChecksRest MapBlockLaws test)
    (L : Laws M) (sp : Spans e l) (sl : l ∈ (List.range n).sublists')
    (ht : T ∈ tables h n) (eq : read (number e) h T = diagram h a)
    (inj : Function.Injective a) :
    ready test n h l T ↔ ClosedThrough h (Set.range a) ∧ ∀ x, Retained h (a x) := by
  have nd := List.nodup_range.sublist (List.mem_sublists'.mp sl)
  rw [ready,and_iff_right sl,and_iff_right ht,check_iff ok nd sp ht,eq,finiteLaws_iff L inj]
  unfold sortedAt
  rw [all_span sp]
  simp only [List.mem_range, read_ord (e := e) ht, read_node (e := e) ht,
    read_vertex (e := e) ht,← retained_iff h a]
  rw [eq]
  rfl

/-- Convert the bounded comparisons without any search for semantic cut values. -/
theorem compares_iff (sp : Spans e l) (sd : Spans (j.trans e) d) (le : h ≤ m)
    (ht : T ∈ tables (m+1) n) (eq : read (number e) (m+1) T = diagram (m+1) a)
    (u : ℕ → ι) (hu : ∀ i ≤ m, z.getD i 0 = number e (u i)) (v : ι) :
    compares h m d l z (number e v) T ↔
    Threshold (m+1) (a v) ∧ (∀ i < m, Parent i (a (u (i+1))) (a (u i))) ∧
    (∀ x, InOrder (a (j x)) → Below (a (j x)) (a v)) ∧
    (∀ x, ∀ i ≤ h, Node i (a (j x)) →
      ∃ r, Similarity i (a (j x)) (a (u i)) (a r) ∧ Below (a r) (a v)) := by
  have path : ∀ i ∈ List.range (m+1), z.getD i 0 ∈ l := by
    intro i hi
    rw [hu i (Nat.le_of_lt_succ (List.mem_range.mp hi))]
    exact (sp _).mpr ⟨_,rfl⟩
  rw [compares,and_iff_right ((sp _).mpr ⟨v,rfl⟩),and_iff_right path]
  have nx (x) : number (j.trans e) x = number e (j x) := rfl
  simp only [all_span sd, some_span sp, nx, List.mem_range,
    read_threshold (e := e) ht, read_ord (e := e) ht, read_below (e := e) ht,
    read_node (e := e) ht]
  rw [eq]
  simp only [threshold_iff,le_refl,true_and,inOrder_iff,below_iff,node_iff]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun i => forall_congr' fun hi => ?_)
    (and_congr Iff.rfl (forall_congr' fun x => ?_)))
  · rw [hu (i+1) hi,hu i hi.le,read_parent (e := e) ht,eq,parent_iff,
      and_iff_right (Nat.succ_lt_succ hi)]
  · simp only [Nat.lt_succ_iff]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [hu i (hi.trans le),and_iff_right (hi.trans le)]
    simp only [read_sim (e := e) ht]
    rw [eq]
    simp only [similarity_iff,Nat.lt_succ_iff,
      and_iff_right (hi.trans le)]

end VCSimpler.FO.Auxiliary.OrbitCertificates
