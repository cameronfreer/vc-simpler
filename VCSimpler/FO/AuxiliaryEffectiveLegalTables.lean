module

public import VCSimpler.FO.AuxiliaryEffectiveLegalRows
public import Mathlib.Data.List.GetD

/-! # The finite family of S3 table queries in a diagram -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveLegal

open EffectiveDiagram Primrec Encodable

variable {M : Type} {m h n : ℕ} {e : M ↪ Fin m} {T : EffectiveDiagram.Table} {d : List ℕ}

theorem all_vectors (sp : Spans e d) (k : ℕ) (P : List ℕ → Prop) :
    (∀ l ∈ vectors d k, P l) ↔ ∀ f : Fin k → M, P (List.ofFn (number e ∘ f)) := by
  refine ⟨fun b f => b _ ((vectors_span sp _ _).mpr ⟨f,rfl⟩),fun b l hl => ?_⟩
  obtain ⟨f,rfl⟩ := (vectors_span sp _ _).mp hl
  exact b f

theorem all_fin (k : ℕ) (P : ℕ → Prop) :
    (∀ j ∈ List.range k, P j) ↔ ∀ j : Fin k, P j.val :=
  ⟨fun b j => b _ (List.mem_range.mpr j.isLt),
   fun b j hj => b ⟨j,List.mem_range.mp hj⟩⟩

def atSlot (l : List ℕ) (i : ℕ) := l.getD i 0

theorem atSlot_ofFn (f : Fin n → ℕ) (i : Fin n) :
    atSlot (List.ofFn f) i.val = f i := by
  rw [atSlot,List.getD_eq_getElem _ _ (by simp)]
  simp

theorem atSlot_zero (f : Fin (n+1) → ℕ) :
    atSlot (List.ofFn f) 0 = f 0 := atSlot_ofFn f 0

def names (T : EffectiveDiagram.Table) (n : ℕ) (t : List ℕ) : Prop :=
  ∀ j ∈ List.range (n+1), threshold T j (atSlot t j)

def light (T : EffectiveDiagram.Table) (i k : ℕ) (x t : List ℕ) : Prop :=
  (∀ j ∈ List.range k, vertex T i (atSlot x j)) ∧
  (∀ j ∈ List.range k, ∀ r ∈ List.range k, j ≠ r →
    weight T i (atSlot x j) (atSlot x r) (atSlot t 0))

theorem names_iff (ht : T ∈ tables h m) (t : Fin (n+1) → M) :
    names T n (List.ofFn (number e ∘ t)) ↔
      ∀ i, @Threshold M (read (number e) h T).model i.val (t i) := by
  simp only [names,all_fin,atSlot_ofFn,Function.comp_apply,read_threshold ht]

theorem light_iff (ht : T ∈ tables h m) {k : ℕ} (i : ℕ) (x : Fin k → M)
    (t : Fin (n+1) → M) :
    light T i k (List.ofFn (number e ∘ x)) (List.ofFn (number e ∘ t)) ↔
      @Light M (read (number e) h T).model k i x (t 0) := by
  simp only [light,all_fin,atSlot_ofFn,atSlot_zero,Function.comp_apply,read_vertex ht,
    read_weight ht,ne_eq,Fin.val_inj,Light]

/-- Positive mathematical level, vertex list, threshold list and positive atoms. -/
abbrev Query := ℕ × List ℕ × List ℕ × EffectiveDiagram.Table

def queryAll (test : Query → Prop) (h : ℕ) (d : List ℕ) (T : EffectiveDiagram.Table) : Prop :=
  ∀ i ∈ List.range h, ∀ k ∈ List.range ((i+2) * width (i+1) + 1),
    ∀ x ∈ vectors d k, ∀ t ∈ vectors d (i+2),
      names T (i+1) t → light T i k x t → test (i+1,x,t,T)

section
variable {α : Type} [Primcodable α]

theorem prAtSlot {x : α → List ℕ} {i : α → ℕ} (hx : Primrec x) (hi : Primrec i) :
    Primrec fun a => atSlot (x a) (i a) := (list_getD 0).comp hx hi

theorem prBound {i : α → ℕ} (hi : Primrec i) :
    Primrec fun a => (i a+2) * width (i a+1) :=
  nat_mul.comp (succ.comp (succ.comp hi)) (primrec_width.comp (succ.comp hi))

theorem prVec {d : α → List ℕ} {k : α → ℕ} (hd : Primrec d) (hk : Primrec k) :
    Primrec fun a => vectors (d a) (k a) := primrec_vectors.comp hd hk

theorem prQuery {test : Query → Prop} (ok : PrimrecPred test) {i : α → ℕ}
    {x t : α → List ℕ} {T : α → EffectiveDiagram.Table}
    (hi : Primrec i) (hx : Primrec x) (ht : Primrec t) (hT : Primrec T) :
    PrimrecPred fun a => test (i a,x a,t a,T a) := ok.comp (hi.pair (hx.pair (ht.pair hT)))

end

theorem primrec_queryAll {test : Query → Prop} (ok : PrimrecPred test) :
    PrimrecPred fun p : Sample => queryAll test p.1 p.2.1 p.2.2 := by
  unfold queryAll names light
  repeat' with_reducible first
    | apply prId
    | apply allSlots
    | apply PrimrecPred.and
    | apply prNe
    | apply implies
    | apply prQuery ok
    | apply pr_vertex
    | apply pr_threshold
    | apply pr_weight
    | apply prAtSlot
    | apply prVec
    | apply prBound
    | apply prRange
    | apply prSucc
    | apply EffectiveLegal.left
    | apply EffectiveLegal.right
    | exact Primrec.const _

/-- Interface for the unsigned finite block check. The sample coordinates
are precisely the two finite lists used by readTable. -/
def ChecksPermitted (test : Query → Prop) : Prop :=
  ∀ {M : Type} [Finite M] {m h : ℕ} {e : M ↪ Fin m} {T : EffectiveDiagram.Table},
    T ∈ tables h m →
    letI := (read (number e) h T).model
    FiniteOrderLaws h M → WeightLaws M →
    ∀ (n k : ℕ) [NeZero n], n ≤ h → k ≤ (n+1)*width n →
    ∀ (x : Fin k → M) (t : Fin (n+1) → M),
      (∀ i, Threshold i.val (t i)) → Light (n-1) x (t 0) →
      (test (n,List.ofFn (number e ∘ x),List.ofFn (number e ∘ t),T) ↔
        Permitted admitted (readTable x t))

theorem queryAll_iff [Finite M] {test : Query → Prop} (ok : ChecksPermitted test)
    (sp : Spans e d) (ht : T ∈ tables h m)
    (ordLaw : @FiniteOrderLaws h M (read (number e) h T).model)
    (wt : @WeightLaws M (read (number e) h T).model) :
    queryAll test h d T ↔ @TableLaws admitted M (read (number e) h T).model := by
  let D := read (number e) h T
  let _ := D.model
  simp only [queryAll,List.mem_range, Nat.lt_succ_iff,all_vectors sp,names_iff ht,light_iff ht]
  constructor
  · intro b n k nz bound x t a c
    have nh : n ≤ h := Diagram.threshold_bound (D := D) rfl (a (Fin.last n))
    apply (ok ht ordLaw wt n k nh bound x t a c).mp
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ i => exact b i nh k bound x t a c
  · intro b i hi k bound x t a c
    exact (ok ht ordLaw wt (i+1) k hi bound x t a c).mpr (b (i+1) k bound x t a c)

/-- S4 only. Its test can assume all earlier unmarked laws. -/
def ChecksMaps (extra : BlockCondition) (test : Sample → Prop) : Prop :=
  ∀ {M : Type} [Finite M] {m h : ℕ} {e : M ↪ Fin m} {d : List ℕ}
    {T : EffectiveDiagram.Table}, d.Nodup → Spans e d → T ∈ tables h m →
    letI := (read (number e) h T).model
    FiniteOrderLaws h M → NodeLaws M → WeightLaws M → RowTyping M → TableLaws admitted M →
    (test (h,d,T) ↔
      (∀ (n : ℕ) [NeZero n], n < h → MapLaws n M) ∧
      (∀ (n : ℕ) [NeZero n], n < h → MapWeightLaws n M) ∧
      (∀ (n : ℕ) [NeZero n], n < h → extra n M))

variable {extra : BlockCondition} {test : Query → Prop} {maps : Sample → Prop}

def finish (test : Query → Prop) (maps : Sample → Prop) (p : Sample) :=
  typedRows p.1 p.2.1 p.2.2 ∧ queryAll test p.1 p.2.1 p.2.2 ∧ maps p

theorem checksRest_of_checks (a : ChecksPermitted test) (b : ChecksMaps extra maps) :
    ChecksRest extra (finish test maps) := by
  intro M f m h e d T nd sp ht ordLaw ndLaw wt
  let _ := (read (number e) h T).model
  change typedRows h d T ∧ queryAll test h d T ∧ maps (h,d,T) ↔ Remaining h M extra
  rw [typedRows_iff sp ht,queryAll_iff a sp ht ordLaw wt]
  exact and_congr_right fun ty => and_congr_right fun tab =>
    b nd sp ht ordLaw ndLaw wt ty tab

theorem primrec_legalInputs_of_checks (a : ChecksPermitted test) (b : ChecksMaps extra maps)
    (pt : PrimrecPred test) (pm : PrimrecPred maps) :
    PrimrecPred (· ∈ legalInputs extra) :=
  primrec_legalInputs (checksRest_of_checks a b)
    (primrec_typedRows.and ((primrec_queryAll pt).and pm))

end VCSimpler.FO.Auxiliary.EffectiveLegal
