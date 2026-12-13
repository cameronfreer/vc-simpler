module

public import VCSimpler.ProcessCount

/-! # The realization order of finite tuple types

At a nonzero limit, realization in a receiver depends only on the smallest
grade of a cover of the tuple. The test models have the size of ω₁, so
the separating argument also applies at uncountable limits below ω₂.
-/

@[expose] public section

namespace VCSimpler.Reading

open Chart Context Coding TauCeti Ordinal Scott UncountableModel

variable {M N : Type*} [chartLanguage.Structure M] [chartLanguage.Structure N]
  {ξ : Ordinal.{0}} {l : M → Stamp} {k : N → Stamp} {n m : ℕ}

def RealizesAt (ξ : Ordinal.{0}) (a : Fin n → M) (N : Type*) [chartLanguage.Structure N] : Prop :=
  ∃ b : Fin n → N, BFEquiv (L := chartLanguage) ξ n a b

def CoverGrade (ξ : Ordinal.{0}) (l : M → Stamp) (a : Fin n → M) (j : ℕ) : Prop :=
  ∃ C : Context ξ l, Set.range a ⊆ Set.range C.point ∧ C.topGrade = j

theorem coverGrade_exists (r : Receiver ξ l) (a : Fin n → M) : ∃ j, CoverGrade ξ l a j := by
  obtain ⟨C,h⟩ := exists_cover r.1 a
  exact ⟨_,C,h,rfl⟩

open Classical in
noncomputable def tupleGrade (r : Receiver ξ l) (a : Fin n → M) : ℕ :=
  Nat.find (coverGrade_exists r a)

/-- Covers avoid any injectivity or closedness assumption on the tuple. -/
theorem realized_iff_grade (lim : Order.IsSuccLimit ξ) (r : Receiver ξ l) (s : Receiver ξ k)
    (a : Fin n → M) : RealizesAt ξ a N ↔ (tupleGrade r a : ℕ∞) ≤ gradeBound ξ k := by
  classical
  unfold tupleGrade
  constructor
  · rintro ⟨b,bf⟩
    obtain ⟨m,C,xs,ys,f,hx,hy,eq,rfl,rfl⟩ := match_at_limit lim r s bf
    let D := r.1.namedChart C xs hx
    have t : Occurs k D ys := ⟨hy,fun i => (eq i).symm⟩
    have witness : CoverGrade ξ l (xs ∘ f) D.topGrade :=
      ⟨⟨m,D,xs,hx,fun _ => rfl⟩,Set.range_comp_subset_range _ _,rfl⟩
    exact (ENat.natCast_le_natCast.mpr (Nat.find_min' (coverGrade_exists r _) witness)).trans t.bound
  · intro h
    obtain ⟨C,hc,eq⟩ := Nat.find_spec (coverGrade_exists r a)
    rw [← eq] at h
    choose f hf using fun i => hc (Set.mem_range_self i)
    obtain ⟨ys,occ⟩ := (s.age C.chart).mpr h
    refine ⟨ys ∘ f,?_⟩
    rw [← show C.point ∘ f = a from funext hf]
    exact ((depth_iff r s C.occurs).mpr occ).comp f

/-- Semantic Rudin–Keisler comparison, testing all small models at this level. -/
def RKLe (ξ : Ordinal.{0}) (a : Fin n → M) (b : Fin m → N) : Prop :=
  ∀ X : Scott.Model.{0}, Reaches X.carrier ξ → RealizesAt ξ b X.carrier → RealizesAt ξ a X.carrier

variable (w : UncountableModel.Stage) (lim : Order.IsSuccLimit w.ξ)
include lim

theorem rkLe_iff (r : Receiver w.ξ l) (s : Receiver w.ξ k) (a : Fin n → M) (b : Fin m → N) :
    RKLe w.ξ a b ↔ tupleGrade r a ≤ tupleGrade s b := by
  constructor
  · intro force
    obtain ⟨U⟩ := samples.{0} w (tupleGrade s b)
    have h := force U.X ⟨_,U.recv⟩ ((realized_iff_grade lim s U.recv b).mpr U.grade.ge)
    exact ENat.natCast_le_natCast.mp (((realized_iff_grade lim r U.recv a).mp h).trans U.grade.le)
  · rintro le X ⟨p,hp⟩ hit
    exact (realized_iff_grade lim r hp a).mpr
      ((ENat.natCast_le_natCast.mpr le).trans ((realized_iff_grade lim s hp b).mp hit))

theorem tupleGrade_of_occurs (r : Receiver w.ξ l) {a : Fin n → M} {D : Chart (Fin n) w.ξ}
    (occ : Occurs l D a) : tupleGrade r a = D.topGrade := by
  classical
  refine le_antisymm (Nat.find_min' (coverGrade_exists r a)
    ⟨⟨n,D,a,occ⟩,Set.Subset.rfl,rfl⟩) ?_
  obtain ⟨U⟩ := samples.{0} w (tupleGrade r a)
  obtain ⟨_,h⟩ := (realized_iff_grade lim r U.recv a).mpr U.grade.ge
  exact ENat.natCast_le_natCast.mp (((depth_iff r U.recv occ).mp h).bound.trans U.grade.le)

/-- Every degree occurs, including degree zero. -/
theorem tupleGrade_surjective (d : ℕ) :
    ∃ (X : Scott.Model.{0}) (p : X.carrier → Stamp) (r : Receiver w.ξ p)
      (n : ℕ) (a : Fin n → X.carrier), tupleGrade r a = d := by
  obtain ⟨U⟩ := samples.{0} w d
  refine ⟨U.X,U.label,U.recv,?_⟩
  rcases d.eq_zero_or_pos with rfl | hd
  · let a : Fin 0 → U.X.carrier := Fin.elim0
    refine ⟨0,a,Nat.eq_zero_of_le_zero ?_⟩
    have h := (realized_iff_grade lim U.recv U.recv a).mp ⟨a,.refl _ _⟩
    exact ENat.natCast_le_natCast.mp (h.trans U.grade.le)
  · obtain ⟨xs,o⟩ := U.recv.has_point ⟨d,hd⟩ U.grade.ge
    exact ⟨1,xs,(tupleGrade_of_occurs w lim U.recv o).trans (topPoint_grade _ _)⟩

/-- Every nonempty lower set of degrees is the whole type list of a single model. -/
theorem realizes_ideal (I : Set ℕ) (ne : I.Nonempty)
    (down : ∀ i j, i ≤ j → j ∈ I → i ∈ I) :
    ∃ X : Scott.Model.{0}, Reaches X.carrier w.ξ ∧
      ∀ (Y : Scott.Model.{0}) (p : Y.carrier → Stamp) (r : Receiver w.ξ p)
        (n : ℕ) (a : Fin n → Y.carrier), RealizesAt w.ξ a X.carrier ↔ tupleGrade r a ∈ I := by
  have bound : ∃ K : ℕ∞, ∀ d : ℕ, (d : ℕ∞) ≤ K ↔ d ∈ I := by
    by_cases b : BddAbove I
    · exact ⟨↑(sSup I),fun d => ENat.natCast_le_natCast.trans
        ⟨fun h => down _ _ h (Nat.sSup_mem ne b),fun h => le_csSup b h⟩⟩
    · refine ⟨⊤,fun d => iff_of_true le_top ?_⟩
      by_contra h
      exact b ⟨d,fun i hi => le_of_not_ge fun h' => h (down _ _ h' hi)⟩
  obtain ⟨K,hK⟩ := bound
  obtain ⟨U⟩ := samples.{0} w K
  refine ⟨U.X,⟨_,U.recv⟩,fun Y p r n a => ?_⟩
  rw [realized_iff_grade lim r U.recv a,U.grade,hK]

end VCSimpler.Reading

