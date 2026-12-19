module

public import VCSimpler.FO.TriangleValidity

/-! # Decidability on all graph sentence codes

A bounded search through program codes certifies the primitive recursiveness
of syntax. Its numerical bound is only used for this certificate. For execution,
effective search uses the direct sentence parser.
-/

@[expose] public section

namespace VCSimpler.FO.GraphValidity

open FirstOrder FirstOrder.Language HubFormulas EffectiveSearch Encodable Denumerable
open scoped EffectiveSearch.Graph

private theorem pair_mono {a b c d : ℕ} (h : a ≤ c) (k : b ≤ d) :
    Nat.pair a b ≤ Nat.pair c d := by
  refine le_trans (b := Nat.pair c b) ?_ ?_
  · rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Nat.pair_lt_pair_left b h).le
  · rcases k.eq_or_lt with rfl | k
    · exact le_rfl
    · exact (Nat.pair_lt_pair_right c k).le

private def limit (b m : ℕ) : ℕ :=
  Nat.rec 0 (fun _ x => Nat.pair (encode ((3, b, b, b) : Op)) x + 1) m

private theorem program_bound {p : Program} {b m : ℕ} (h : Bounded p m b) :
    encode p ≤ limit b m := by
  induction m generalizing p with
  | zero =>
    have he : p = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h.1)
    subst p
    exact le_rfl
  | succ m ih =>
    cases p with
    | nil => exact Nat.zero_le _
    | cons o p =>
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h.2 o List.mem_cons_self
      have ho : encode o ≤ encode ((3, b, b, b) : Op) :=
        pair_mono h₁ (pair_mono h₂ (pair_mono h₃ h₄))
      have hp : Bounded p m b :=
        ⟨Nat.le_of_succ_le_succ h.1, fun i hi => h.2 i (List.mem_cons_of_mem _ hi)⟩
      exact Nat.succ_le_succ (pair_mono ho (ih hp))

private theorem prim_limit : Primrec fun x => limit x x := by
  have hop : Primrec fun b : ℕ => encode ((3, b, b, b) : Op) :=
    Primrec.encode.comp ((Primrec.const 3).pair (Primrec.id.pair (Primrec.id.pair Primrec.id)))
  exact Primrec.nat_rec' (h := fun (b : ℕ) (p : ℕ × ℕ) =>
      Nat.pair (encode ((3, b, b, b) : Op)) p.2 + 1) Primrec.id (.const 0)
    (Primrec.succ.comp (Primrec₂.natPair.comp (hop.comp .fst) (Primrec.snd.comp .snd))).to₂

/-- Well-formedness of graph sentence codes is primitive recursive. -/
theorem prim_sentence : PrimrecPred fun x => ∃ φ : lang.Sentence, φ.code = x := by
  have hs : Primrec fun x : ℕ => (List.range (limit x x + 1)).any fun m =>
      generate (ofNat Program m) == x :=
    Primrec.list_any (Primrec.list_range.comp (Primrec.succ.comp prim_limit))
      (Primrec.beq.comp (prim_generate.comp ((Primrec.ofNat Program).comp Primrec.snd))
        Primrec.fst).to₂
  apply ((Primrec.eq.comp prim_arity (Primrec.const 0)).and
    (Primrec.eq.comp hs (Primrec.const true))).of_eq
  intro x
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨h0, m, _, hm⟩
    obtain ⟨n, φ, he⟩ := generate_good (ofNat Program m)
    have he' := he.trans hm
    rw [← he', arity_code] at h0
    subst n
    exact ⟨φ, he'⟩
  · rintro ⟨φ, rfl⟩
    obtain ⟨p, hp, hb⟩ := generate_bounded φ
    exact ⟨arity_code φ, encode p, Nat.lt_succ_of_le (program_bound hb),
      by rw [ofNat_encode, hp]⟩

/-- A c.e. set of graph axioms has c.e. semantic consequences, including
when the theory is incomplete or inconsistent. -/
theorem re_consequences {T : lang.Theory} (ha : REPred (axiomCodes T)) :
    REPred (consequences T) := by
  obtain ⟨c, hc⟩ := TauCeti.Enumeration.rePred_iff_exists_code.mp ha
  have hs : REPred fun p : ℕ × ℕ => consequences (∅ : lang.Theory) (query c p) :=
    re_validity.comp (primrec_query c).to_comp
  apply (re_sentence.and (REPred.exists hs)).of_eq
  intro x
  constructor
  · rintro ⟨⟨φ, rfl⟩, s, h⟩
    exact (consequences_iff_stage c hc _).mpr ⟨s, (query_iff c hc φ s).mp h⟩
  · intro h
    obtain ⟨φ, rfl, hp⟩ := h
    obtain ⟨s, hs⟩ := (consequences_iff_stage c hc _).mp ((consequences_code φ).mpr hp)
    exact ⟨⟨φ, rfl⟩, s, (query_iff c hc φ s).mpr hs⟩

/-- Decidability for every complete c.e. graph theory, on all natural numbers.
Malformed inputs are outside the predicate. -/
theorem decidable_codes {T : lang.Theory} (h : T.IsComplete) (ha : REPred (axiomCodes T)) :
    ComputablePred (consequences T) :=
  computable_codes h (re_consequences ha) prim_sentence.computablePred

end VCSimpler.FO.GraphValidity
