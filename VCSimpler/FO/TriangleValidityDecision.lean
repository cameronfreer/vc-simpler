module

public import VCSimpler.FO.TriangleValidityCodes

/-! # Executable proof search using finite tables

Only the addresses read by a finite batch of tests need to be assigned bits.
The searches over axiom stages and finite batches are interleaved by pairing.
-/

@[expose] public section

namespace VCSimpler.FO.GraphValidity

open FirstOrder FirstOrder.Language HubFormulas EffectiveSearch TauCeti
open Nat.Partrec (Code)
open scoped EffectiveSearch.Graph

def addr (t x y : ℕ) := Nat.pair t (Nat.pair x y)

def addresses (c : ℕ) (z : Index) : List ℕ :=
  let (n, i, j, k, l, e, x, y) := z
  let a := generate x
  let b := generate y
  [addr 2 c 0, addr 0 i i, addr 0 i j, addr 0 j i, addr 0 j k, addr 0 i k,
   addr 0 j l, addr 1 i j, addr 1 k l, addr 2 (FormulaCode.bot n) e,
   addr 2 (equalCode n i j) e, addr 0 (slot e n i) (slot e n j),
   addr 2 (edgeCode n i j) e, addr 1 (slot e n i) (slot e n j),
   addr 2 (FormulaCode.imp a b) e, addr 2 a e, addr 2 b e,
   addr 2 (FormulaCode.all a) e, addr 2 a (Nat.pair e i),
   addr 2 a (Nat.pair e (witness a e))]

private theorem agree (c : ℕ) (z : Index) (u v : Table)
    (h : ∀ i ∈ addresses c z, u i = v i) : condition (c, z) u ↔ condition (c, z) v := by
  rcases z with ⟨n, i, j, k, l, e, x, y⟩
  simp only [condition, check, same, sat, link, cell]
  simp only [addresses, addr, List.forall_mem_cons] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, _⟩ := h
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17, h18, h19, h20]

def writeBit (i : ℕ) (b : Bool) (u : Table) : Table :=
  fun j => if j = i then b else u j

def assignments : List ℕ → List Table
  | [] => [fun _ => false]
  | i :: l => (assignments l).flatMap fun u => [writeBit i false u, writeBit i true u]

private theorem covers (l : List ℕ) (u : Table) :
    ∃ v ∈ assignments l, ∀ i ∈ l, u i = v i := by
  induction l with
  | nil => exact ⟨_, List.mem_cons_self, by simp⟩
  | cons i l ih =>
    obtain ⟨v, hv, he⟩ := ih
    refine ⟨writeBit i (u i) v, List.mem_flatMap.mpr ⟨v, hv, ?_⟩, ?_⟩
    · cases u i <;> simp
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · simp [writeBit]
      by_cases h : j = i
      · simp [writeBit, h]
      · simp [writeBit, h, he j hj]

scoped instance decidableCondition (c : ℕ) (i : Index) (u : Table) : Decidable (condition (c, i) u) := by
  unfold condition check same link sat cell
  infer_instance

/-- Check a proposed finite refutation of a countermodel. -/
def refutes (c : ℕ) (l : List Index) : Bool :=
  (assignments (l.flatMap (addresses c)).eraseDups).all fun u =>
    l.any fun i => decide (¬condition (c, i) u)

theorem refutes_iff (c : ℕ) (l : List Index) :
    refutes c l = true ↔ ¬ ∃ u, ∀ i ∈ l, condition (c, i) u := by
  simp only [refutes, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro h ⟨u, hu⟩
    obtain ⟨v, hv, he⟩ := covers (l.flatMap (addresses c)).eraseDups u
    obtain ⟨i, hi, hn⟩ := h v hv
    exact hn ((agree c i u v fun j hj => he j (List.mem_eraseDups.mpr
      (List.mem_flatMap.mpr ⟨i, hi, hj⟩))).mp (hu i hi))
  · intro h u _
    by_contra! hn
    exact h ⟨u, hn⟩

theorem exists_refutation (φ : lang.Sentence) :
    (∃ l, refutes φ.code l = true) ↔ (∅ : lang.Theory) ⊨ᵇ φ := by
  rw [valid_iff_no_table]
  constructor
  · rintro ⟨l, hl⟩ ⟨u, hu⟩
    exact (refutes_iff _ _).mp hl ⟨u, fun i _ => (condition_iff _ _).mpr hu i⟩
  · intro hn
    by_contra! hall
    apply hn
    obtain ⟨u, hu⟩ := CompactSpace.iInter_nonempty
      (t := fun i => {u | condition (φ.code, i) u})
      (fun i => local_condition.closed (φ.code, i)) (by
        intro s
        have hh : ¬refutes φ.code s.toList = true := by simp [hall]
        obtain ⟨u, hu⟩ := of_not_not (hh ∘ (refutes_iff _ _).mpr)
        exact ⟨u, Set.mem_iInter₂.mpr fun i hi => hu i (Finset.mem_toList.mpr hi)⟩)
    exact ⟨u, (condition_iff _ _).mp (Set.mem_iInter.mp hu)⟩

/-- A bounded step of the pure validity search on arbitrary numeric inputs.
The second argument codes a finite set of tests. -/
def validityStep (x k : ℕ) : Bool :=
  match readSentence lang x with
  | some _ => refutes x (Denumerable.ofNat (List Index) k)
  | none => false

theorem validityStep_iff (x : ℕ) :
    (∃ k, validityStep x k = true) ↔ consequences (∅ : lang.Theory) x := by
  constructor
  · rintro ⟨k, hk⟩
    unfold validityStep at hk
    split at hk
    · rename_i φ hφ
      obtain rfl := readSentence_sound hφ
      exact ⟨φ, rfl, (exists_refutation φ).mp ⟨_, hk⟩⟩
    · contradiction
  · rintro ⟨φ, rfl, hv⟩
    obtain ⟨l, hl⟩ := (exists_refutation φ).mpr hv
    exact ⟨Encodable.encode l, by simpa [validityStep] using hl⟩

variable {T : lang.Theory}

/-- Inspect one axiom stage and one finite refutation, given as a pair. -/
def attempt (a : Code) (x k : ℕ) : Bool :=
  refutes (query a (x, k.unpair.1)) (Denumerable.ofNat (List Index) k.unpair.2)

theorem attempt_iff (a : Code) (ha : ∀ x, axiomCodes T x ↔ (a.eval x).Dom)
    (φ : lang.Sentence) : (∃ k, attempt a φ.code k = true) ↔ T ⊨ᵇ φ := by
  have hq (s : ℕ) : (∃ l, refutes (query a (φ.code, s)) l = true) ↔
      finiteConsequence lang (Finset.equivBitIndices.symm (a.domStage s), φ.code) := by
    rw [← query_iff a ha φ s]
    have hc : ∃ ψ : lang.Sentence, ψ.code = query a (φ.code, s) := by
      have good : ∀ n ∈ batch a s, ∃ θ : lang.Sentence, θ.code = n := by
        intro n hn
        rw [batch, List.mem_filterMap] at hn
        obtain ⟨m, _, hm⟩ := hn
        split at hm <;> try contradiction
        cases Option.some.inj hm
        obtain ⟨θ, _, he⟩ := (ha n).mpr (Code.exists_mem_domStage_iff.mp
          ⟨s, Code.mem_domStage.mpr (by assumption)⟩)
        exact ⟨θ, he⟩
      unfold query
      dsimp only
      generalize batch a s = l at *
      induction l with
      | nil => exact ⟨φ, rfl⟩
      | cons n l ih =>
        obtain ⟨θ, ht⟩ := good n List.mem_cons_self
        obtain ⟨ψ, hp⟩ := ih fun i hi => good i (List.mem_cons_of_mem _ hi)
        exact ⟨θ.imp ψ, by rw [BoundedFormula.code_imp, ht, hp, List.foldr_cons]⟩
    obtain ⟨ψ, he⟩ := hc
    rw [← he, consequences_code, exists_refutation]
  rw [← consequences_code, consequences_iff_stage a ha]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k.unpair.1, (hq _).mp ⟨_, hk⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨l, hl⟩ := (hq s).mpr hs
    exact ⟨Nat.pair s (Encodable.encode l), by
      simpa only [attempt, Nat.unpair_pair, Denumerable.ofNat_encode] using hl⟩

theorem search_terminates (a : Code) (ha : ∀ x, axiomCodes T x ↔ (a.eval x).Dom)
    (h : T.IsComplete) (φ : lang.Sentence) :
    ∃ k, attempt a φ.code k = true ∨ attempt a φ.not.code k = true := by
  rcases h.2 φ with hp | hn
  · obtain ⟨k, hk⟩ := (attempt_iff a ha φ).mpr hp
    exact ⟨k, .inl hk⟩
  · obtain ⟨k, hk⟩ := (attempt_iff a ha φ.not).mpr hn
    exact ⟨k, .inr hk⟩

/-- The only program supplied is the recognizer of the axioms. -/
def decideSentence (a : Code) (ha : ∀ x, axiomCodes T x ↔ (a.eval x).Dom)
    (h : T.IsComplete) (φ : lang.Sentence) : Bool :=
  attempt a φ.code (Nat.find (search_terminates a ha h φ))

theorem decideSentence_iff (a : Code) (ha : ∀ x, axiomCodes T x ↔ (a.eval x).Dom)
    (h : T.IsComplete) (φ : lang.Sentence) : decideSentence a ha h φ = true ↔ T ⊨ᵇ φ := by
  refine ⟨fun hs => (attempt_iff a ha φ).mp ⟨_, hs⟩, fun hp => ?_⟩
  refine (Nat.find_spec (search_terminates a ha h φ)).resolve_right fun hn => ?_
  exact (h.models_not_iff φ).mp ((attempt_iff a ha φ.not).mp ⟨_, hn⟩) hp

/-- A decision procedure on typed graph sentences. -/
@[instance_reducible]
def decider (a : Code) (ha : ∀ x, axiomCodes T x ↔ (a.eval x).Dom)
    (h : T.IsComplete) : DecidablePred (fun φ : lang.Sentence => T ⊨ᵇ φ) :=
  fun φ => decidable_of_iff _ (decideSentence_iff a ha h φ)

/-- Execute the same decision procedure on numbers, rejecting malformed inputs. -/
def decideNat (a : Code) (ha : ∀ x, axiomCodes T x ↔ (a.eval x).Dom)
    (h : T.IsComplete) (x : ℕ) : Bool :=
  match readSentence lang x with
  | some φ => decideSentence a ha h φ
  | none => false

theorem decideNat_iff (a : Code) (ha : ∀ x, axiomCodes T x ↔ (a.eval x).Dom)
    (h : T.IsComplete) (x : ℕ) : decideNat a ha h x = true ↔ consequences T x := by
  constructor
  · unfold decideNat
    split
    · rename_i φ hφ
      exact fun hs => ⟨φ, readSentence_sound hφ, (decideSentence_iff a ha h φ).mp hs⟩
    · simp
  · rintro ⟨φ, rfl, hp⟩
    simpa [decideNat] using (decideSentence_iff a ha h φ).mpr hp

/-- The executable decider also computes a recursive function in mathlib's sense. -/
theorem computable_decideNat (a : Code) (ha : ∀ x, axiomCodes T x ↔ (a.eval x).Dom)
    (h : T.IsComplete) : Computable (decideNat a ha h) := by
  have hre : REPred (axiomCodes T) := TauCeti.Enumeration.rePred_iff_exists_code.mpr ⟨a, ha⟩
  obtain ⟨f, hf, he⟩ := ComputablePred.computable_iff.mp (decidable_codes h hre)
  apply hf.of_eq
  intro x
  rw [Bool.eq_iff_iff, decideNat_iff, he]

end VCSimpler.FO.GraphValidity
