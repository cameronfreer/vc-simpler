module

public import VCSimpler.GeneratedCover
public import VCSimpler.GeneratedUnique

/-! # Passing to the generated chart costs no moves at infinite depth

The unnamed entries of the chart can be played in finitely many moves.
Uniqueness makes the replies independent of the finite depth requested.
The same entries continue to work as the position grows.
-/

@[expose] public section

namespace VCSimpler.Reading

open TauCeti Ordinal Coding Chart Context

variable {M N : Type*} [chartLanguage.Structure M] [chartLanguage.Structure N]
  {ξ η : Ordinal.{0}} {l : M → Stamp} {k : N → Stamp}

private theorem cover_depth {m n} {C : BaseChart m} {f : Fin n → Fin m}
    (v : Lawful η k) (gen : ∀ D : Finset (Fin m), C.val.closed D →
      (∀ i, f i ∈ D) → D = Finset.univ)
    {xs : Fin m → M} {ys : Fin m → N} (hx : Names C xs) (hy : Names C ys)
    {p q} {a : Fin p → M} {b : Fin p → N} {z : Fin q → M} {w : Fin q → N}
    (root : ∀ i, ∃ j, xs (f i) = a j ∧ ys (f i) = b j)
    (parts : ∀ j, (∃ i, z j = a i ∧ w j = b i) ∨ (∃ i, z j = xs i ∧ w j = ys i))
    (inf : ω ≤ ξ) (h : BFEquiv (L := chartLanguage) ξ p a b) :
    BFEquiv (L := chartLanguage) ξ q z w := by
  induction ξ using Ordinal.limitRecOn generalizing p q with
  | zero => exact (omega0_pos.not_ge inf).elim
  | limit α lim ih =>
    have smallCase (β : Ordinal.{0}) (lt : β < ω) : BFEquiv (L := chartLanguage) β q z w := by
      have le := (Ordinal.isSuccLimit_omega0.add_natCast_lt lt m).le.trans inf
      obtain ⟨t, e⟩ := BFEquiv.exists_bfEquiv_append m (h.mono le) xs
      have names : Names C t := by
        have d : BFEquiv (L := chartLanguage) β m xs t := by
          simpa [Function.comp_def] using e.comp (Fin.natAdd p)
        exact ((BFEquiv.zero.mp (d.mono bot_le)).rel_iff C id).mp hx
      have same : t ∘ f = ys ∘ f := by
        funext i
        obtain ⟨j, x, y⟩ := root i
        have e' := (BFEquiv.zero.mp (e.mono bot_le)).holds
          (.eq (Fin.natAdd p (f i)) (Fin.castAdd m j))
        simpa [Function.comp_def, y] using e'.mp (by simpa using x)
      obtain rfl := generated_unique v gen names hy same
      have entry (j) : ∃ i, Fin.append a xs i = z j ∧ Fin.append b t i = w j := by
        rcases parts j with ⟨i,x,y⟩|⟨i,x,y⟩
        · exact ⟨Fin.castAdd m i, by simp [x,y]⟩
        · exact ⟨Fin.natAdd p i, by simp [x,y]⟩
      choose g zg wg using entry
      rw [← show Fin.append a xs ∘ g = z from funext zg,
          ← show Fin.append b t ∘ g = w from funext wg]
      exact e.comp g
    rw [BFEquiv.limit lim]
    intro β lt
    rcases lt_or_ge β ω with small | big
    · exact smallCase β small
    · exact ih β lt root parts big (h.mono lt.le)
  | add_one α ih =>
    have lo : ω ≤ α := le_of_not_gt fun small => (Ordinal.isSuccLimit_omega0.succ_lt small).not_ge inf
    obtain ⟨prev, forth, back⟩ := (BFEquiv.add_one α a b).mp h
    have step (x : M) (y : N)
        (e : BFEquiv (L := chartLanguage) α (p+1) (Fin.snoc a x) (Fin.snoc b y)) :
        BFEquiv (L := chartLanguage) α (q+1) (Fin.snoc z x) (Fin.snoc w y) := by
      apply ih _ _ lo e
      · intro i
        obtain ⟨j,hj⟩ := root i
        exact ⟨j.castSucc, by simpa using hj⟩
      · intro j
        induction j using Fin.lastCases with
        | last => exact .inl ⟨Fin.last p, by simp⟩
        | cast j =>
          simp only [Fin.snoc_castSucc]
          rcases parts j with ⟨i,hi⟩|h
          · exact .inl ⟨i.castSucc, by simpa using hi⟩
          · exact .inr h
    exact (BFEquiv.add_one α z w).mpr ⟨ih root parts lo prev,
      fun x => (forth x).imp (step x), fun y => (back y).imp fun x => step x y⟩

/-- At infinite depth a tuple match extends to its finite closure at the very same depth. -/
theorem extend_generated {m n} {C : BaseChart m} {f : Fin n → Fin m}
    (v : Lawful η k) (gen : ∀ D : Finset (Fin m), C.val.closed D →
      (∀ i, f i ∈ D) → D = Finset.univ)
    {xs : Fin m → M} {b : Fin n → N} (hx : Names C xs)
    (inf : ω ≤ ξ) (h : BFEquiv (L := chartLanguage) ξ n (xs ∘ f) b) :
    ∃ ys, BFEquiv (L := chartLanguage) ξ m xs ys ∧ ys ∘ f = b := by
  have le : (0 : Ordinal.{0}) + m ≤ ξ := by
    rw [zero_add]
    exact (natCast_lt_omega0 m).le.trans inf
  obtain ⟨ys, e, rfl⟩ := extend_cover (h.mono le) xs f rfl
  have hy := ((BFEquiv.zero.mp e).rel_iff C id).mp hx
  exact ⟨ys, cover_depth v gen hx hy (fun i => ⟨i,rfl,rfl⟩)
    (fun i => .inr ⟨i,rfl,rfl⟩) inf h, rfl⟩

theorem depth_iff_match_infinite (inf : ω ≤ ξ) {n} {a : Fin n → M} {b : Fin n → N}
    (u : Receiver ξ l) (v : Receiver ξ k) :
    BFEquiv (L := chartLanguage) ξ n a b ↔ Match l k a b := by
  refine ⟨fun h => ?_, Match.depth ξ u v⟩
  obtain ⟨m, C, xs, f, hx, rfl, gen⟩ := generated_cover u.1 a
  obtain ⟨ys, e, he⟩ := extend_generated v.1 gen hx inf h
  exact ⟨_, C, xs, ys, f, hx, ((BFEquiv.zero.mp (e.mono bot_le)).rel_iff C id).mp hx,
    stamps_of_depth _ u v e, rfl, he⟩

end VCSimpler.Reading
