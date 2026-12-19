module

public import VCSimpler.InternalCount
public import VCSimpler.GeneratedDepth

/-! # Finite bounds on tuple orbits in a terminal receiver -/

@[expose] public section

namespace VCSimpler.Reading

open TauCeti Ordinal Coding Chart Context

universe u

/-- Fix a seed once for the receiver. A match at depth `ξ + 1` on any named
cover of a tuple with this seed extends to every depth. -/
private theorem terminal_seed {M : Type u} [chartLanguage.Structure M]
    {ξ : Ordinal.{0}} {l : M → Stamp} (rec : Receiver ξ l)
    (terminal : ¬ Reaches M (Order.succ ξ)) :
    ∃ (d : ℕ) (seed : Fin d → M), ∀ {n m} {a : Fin n → M} {D : BaseChart m}
      {xs ys : Fin m → M} {f : Fin (n + d) → Fin m},
      Names D xs → xs ∘ f = Fin.append a seed →
      BFEquiv (L := chartLanguage) (ξ + 1) m xs ys →
      ∀ α : Ordinal.{0}, BFEquiv (L := chartLanguage) α m xs ys := by
  obtain ⟨d, seed, key⟩ : ∃ (d : ℕ) (seed : Fin d → M),
      Determines l (Set.range seed) ξ ∨ ∃ K, ExactAbove l ∅ (boundedClass ξ K) := by
    obtain ⟨s, key⟩ := terminal_key rec terminal
    rcases s with ⟨_, C⟩ | K
    · obtain ⟨zs, _, det⟩ := key
      exact ⟨_, zs, .inl det⟩
    · exact ⟨0, Fin.elim0, .inr ⟨K, key⟩⟩
  refine ⟨d, seed, ?_⟩
  intro n m a D xs ys f hx eq h
  let C := rec.1.namedChart D xs hx
  have src : Occurs l C xs := ⟨hx, fun _ => rfl⟩
  have dst := (depth_iff rec rec src).mp (h.mono le_self_add)
  rcases key with det | ⟨K, above⟩
  · have incl : Set.range seed ⊆ Set.range xs := by
      rintro _ ⟨i, rfl⟩
      exact ⟨f (Fin.natAdd n i), by simpa using congrFun eq (Fin.natAdd n i)⟩
    have left := det.larger incl
    have right := transfer_one rec rec src h left
    exact (compare_exact_above rec.1 rec.1 (exact_above_determining rec left)
      (exact_above_determining rec right) C xs ys src dst (Set.Subset.refl _) (Set.Subset.refl _)).2
  · exact (compare_exact_above rec.1 rec.1 above above C xs ys src dst
      (Set.empty_subset _) (Set.empty_subset _)).2

/-- Each tuple in a terminal receiver stabilizes at a finite offset from `ξ`.
The offset depends on a cover of the tuple together with a fixed terminal seed. -/
theorem terminal_internal_le {M : Type u} [chartLanguage.Structure M]
    {ξ : Ordinal.{0}} {l : M → Stamp} (rec : Receiver ξ l)
    (terminal : ¬ Reaches M (Order.succ ξ)) :
    internalScottRank (L := chartLanguage) M ≤ Ordinal.lift.{u} (ξ + ω) := by
  obtain ⟨d, seed, upgrade⟩ := terminal_seed rec terminal
  have stable := (Scott.process_le (M := M) (ξ + ω)).mpr (terminal_stable rec terminal)
  have high := (selfStabilizationOrdinal_le_iff (L := chartLanguage) M).mp stable
  rw [internalScottRank_le_iff]
  intro n a
  -- Fix the cover before choosing any tuple to compare with a.
  obtain ⟨m, D, xs, f, diag, eq⟩ := common_cover rec.1 (Fin.append a seed)
  have root : xs ∘ (f ∘ Fin.castAdd d) = a := by
    rw [← Function.comp_assoc, eq]
    simp [Function.comp_def]
  have small : ξ + 1 + (m : Ordinal) < ξ + ω := by
    rw [add_assoc]
    exact add_lt_add_right (by simpa using natCast_lt_omega0 (1 + m)) ξ
  refine lt_of_le_of_lt (orbitRank_le a ?_) (Ordinal.lift_lt.mpr small)
  rw [mem_orbitStable_iff]
  intro b bf β
  obtain ⟨ys, h, he⟩ := extend_cover (ξ := ξ + 1) ((BFEquiv.lift _ _ _).mp bf) xs _ root
  have both := upgrade (names_self diag) eq h (ξ + ω)
  rw [← root, ← he]
  exact high.bfEquiv_of_bfEquiv ((BFEquiv.lift (ξ + ω) _ _).mpr (both.comp _))

/-- At infinite depth the generated cover costs no further moves, so the
seed length plus one bounds the offset uniformly over all tuples. -/
theorem terminal_uniform_bound {M : Type u} [chartLanguage.Structure M]
    {ξ : Ordinal.{0}} {l : M → Stamp} (rec : Receiver ξ l)
    (terminal : ¬ Reaches M (Order.succ ξ)) (inf : ω ≤ ξ) :
    ∃ k : ℕ, Scott.processRank M ≤ Ordinal.lift.{u} (ξ + (k : Ordinal)) := by
  obtain ⟨d, seed, upgrade⟩ := terminal_seed rec terminal
  refine ⟨d + 1, (Scott.process_le _).mpr ?_⟩
  rw [Nat.add_comm d 1, Nat.cast_add, Nat.cast_one, ← add_assoc, selfStabilizesCompletely_def]
  intro n a b
  refine ⟨fun bf => ?_, fun bf => bf.mono le_self_add⟩
  obtain ⟨other, paired⟩ := BFEquiv.exists_bfEquiv_append d bf seed
  obtain ⟨m, D, xs, f, hx, eq, gen⟩ := generated_cover rec.1 (Fin.append a seed)
  rw [← eq] at paired
  obtain ⟨ys, h, he⟩ := extend_generated rec.1 gen hx (inf.trans le_self_add) paired
  have both := (upgrade hx eq h (ξ + 1 + d + 1)).comp f
  rw [eq, he] at both
  simpa [Function.comp_def] using both.comp (Fin.castAdd d)

end VCSimpler.Reading
