module

public import VCSimpler.Degrees
public import Mathlib.Order.Ideal

/-! # Countable witnesses for the realization order

A condition is a bounded chart on a finite subset of ℕ. For each
possible request meet the cofinal set of conditions which have either
answered that request or become incompatible with its root.
-/

@[expose] public section

namespace VCSimpler.UncountableModel

open Chart Ordinal Set

variable {w : Height} {K : ℕ∞}

/-- The exact side condition for adjoining a point. -/
theorem small_point (seed : 0 < w.ξ ∨ 1 ≤ K) :
    ∃ D : Chart (Fin 1) w.ξ, (D.topGrade : ℕ∞) ≤ K := by
  rcases seed with pos|one
  · let D := Uniform.departing (Fin 1) 1 pos
    have grade : D.topGrade = 0 := D.tables.grade_eq_zero_iff.mpr (by ext; simp [D,Uniform.departing,finalTop])
    exact ⟨D,by simp [grade]⟩
  · exact ⟨topPoint w.ξ 1,by simpa using one⟩

private def Task (w : Height) (K : ℕ∞) :=
  ℕ ⊕ (Σ A : Node w ℕ K, Chart (Fin (A.n + 1)) w.ξ)

private def done : Task w K → Node w ℕ K → Prop
  | .inl x, B => x ∈ range B.pt
  | .inr ⟨A,D⟩, B => A.c.Embeds D (Fin.castAddEmb 1) → D.topGrade ≤ K →
      (∃ C, B ≤ C ∧ A ≤ C) → Accepts A D B

private theorem dense (seed : 0 < w.ξ ∨ 1 ≤ K) (t : Task w K) (B : Node w ℕ K) :
    ∃ C, done t C ∧ B ≤ C := by
  rcases t with x | ⟨A,D⟩
  · by_cases old : x ∈ range B.pt
    · exact ⟨B,old,le_rfl⟩
    let A := Node.empty w ℕ K
    have ab : A ≤ B := by
      let f : Fin 0 ↪ Fin B.n := ⟨Fin.elim0, Function.injective_of_subsingleton _⟩
      exact ⟨f,Generic.empty_embeds B.c f,fun i => Fin.elim0 i⟩
    obtain ⟨D,grade⟩ := small_point (w := w) seed
    let E : A.Extra x := ⟨D,Generic.empty_embeds D (Fin.castAddEmb 1),
      grade,fun h => old (Node.range_le ab h)⟩
    obtain ⟨F,_⟩ := E.grow ab old
    exact ⟨F.node,F.last,F.contains⟩
  · by_cases ready : A.c.Embeds D (Fin.castAddEmb 1) ∧ D.topGrade ≤ K ∧
        ∃ C, B ≤ C ∧ A ≤ C
    · obtain ⟨emb,le,C,bc,ac⟩ := ready
      obtain ⟨x,_,fresh⟩ := Set.infinite_univ.exists_notMem_finite (finite_range C.pt)
      let E : A.Extra x := ⟨D,emb,le,fun h => fresh (Node.range_le ac h)⟩
      obtain ⟨F,g,hg,eq⟩ := E.grow ac fresh
      refine ⟨F.node,fun _ _ _ => ⟨g,hg,fun i => ?_⟩,bc.trans F.contains⟩
      exact (eq _).trans (Fin.append_left A.pt (fun _ : Fin 1 => x) i)
    · exact ⟨B,fun e b c => (ready ⟨e,b,c⟩).elim,le_rfl⟩

theorem countable_complete_at (w : Height) (small : w.ξ < ω₁) (K : ℕ∞)
    (seed : 0 < w.ξ ∨ 1 ≤ K) :
    ∃ S : Set (Node w ℕ K), Complete S := by
  classical
  have cnt (n : ℕ) : Countable (Chart (Fin n) w.ξ) := countable_at w.ξ small n
  let code (A : Node w ℕ K) : Σ n, Chart (Fin n) w.ξ × (Fin n → ℕ) := ⟨A.n,A.c,A.pt⟩
  have nodes : Countable (Node w ℕ K) := by
    apply Function.Injective.countable (f := code)
    rintro ⟨n,c,⟨f,h⟩,b⟩ ⟨m,d,⟨g,k⟩,u⟩ eq
    simp only [code,Sigma.mk.injEq] at eq
    obtain ⟨rfl,e⟩ := eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (eq_of_heq e)
    rfl
  have : Countable (Task w K) := by unfold Task; infer_instance
  let := Encodable.ofCountable (Task w K)
  let Q (t : Task w K) : Order.Cofinal (Node w ℕ K) := ⟨{B | done t B},dense seed t⟩
  let z := Node.empty w ℕ K
  let I := Order.idealOfCofinals z Q
  refine ⟨I,I.directed',Order.mem_idealOfCofinals z Q,?_,?_⟩
  · intro x
    obtain ⟨B,hx,hb⟩ := Order.cofinal_meets_idealOfCofinals z Q (.inl x)
    exact ⟨B,hb,hx⟩
  · intro A ha D e _ b
    obtain ⟨B,h,hb⟩ := Order.cofinal_meets_idealOfCofinals z Q (.inr ⟨A,D⟩)
    obtain ⟨C,_,bc,ac⟩ := I.directed' B hb A ha
    exact ⟨B,hb,h e b ⟨C,bc,ac⟩⟩

theorem countable_complete (w : Stage) (small : w.ξ < ω₁) (K : ℕ∞) :
    ∃ S : Set (Node w.toHeight ℕ K), Complete S :=
  countable_complete_at w.toHeight small K (.inl w.pos)

end VCSimpler.UncountableModel

namespace VCSimpler.Reading

open Chart Context Coding TauCeti Ordinal Scott UncountableModel

theorem countable_samples (w : Stage) (small : w.ξ < ω₁) (K : ℕ∞) :
    ∃ U : Sample.{0} w.ξ K, Countable U.X.carrier := by
  obtain ⟨_,h⟩ := countable_complete w small K
  exact ⟨sampleOfComplete h,show Countable ℕ by infer_instance⟩

variable {M N : Type*} [chartLanguage.Structure M] [chartLanguage.Structure N]
  {l : M → Stamp} {k : N → Stamp} {n m : ℕ}

/-- It suffices to test realization on countable models alone. -/
theorem countable_rkLe_iff (w : Stage) (small : w.ξ < ω₁) (lim : Order.IsSuccLimit w.ξ)
    (r : Receiver w.ξ l) (s : Receiver w.ξ k) (a : Fin n → M) (b : Fin m → N) :
    (∀ X : Scott.Model.{0}, Countable X.carrier → Reaches X.carrier w.ξ →
      RealizesAt w.ξ b X.carrier → RealizesAt w.ξ a X.carrier) ↔
      tupleGrade r a ≤ tupleGrade s b := by
  constructor
  · intro force
    obtain ⟨U,cnt⟩ := countable_samples w small (tupleGrade s b)
    have h := force U.X cnt ⟨_,U.recv⟩ ((realized_iff_grade lim s U.recv b).mpr U.grade.ge)
    exact ENat.natCast_le_natCast.mp (((realized_iff_grade lim r U.recv a).mp h).trans U.grade.le)
  · exact fun le X _ => (rkLe_iff w lim r s a b).mpr le X

/-- Countable representatives for all lists at a countable limit. -/
theorem countable_realizes_ideal (w : Stage) (small : w.ξ < ω₁) (lim : Order.IsSuccLimit w.ξ)
    (I : Set ℕ) (ne : I.Nonempty) (down : ∀ i j, i ≤ j → j ∈ I → i ∈ I) :
    ∃ X : Scott.Model.{0}, Countable X.carrier ∧ Reaches X.carrier w.ξ ∧
      ∀ (Y : Scott.Model.{0}) (p : Y.carrier → Stamp) (r : Receiver w.ξ p)
        (n : ℕ) (a : Fin n → Y.carrier), RealizesAt w.ξ a X.carrier ↔ tupleGrade r a ∈ I := by
  obtain ⟨X,⟨p,hp⟩,test⟩ := realizes_ideal w lim I ne down
  obtain ⟨U,cnt⟩ := countable_samples w small (gradeBound w.ξ p)
  refine ⟨U.X,cnt,⟨_,U.recv⟩,fun Y q r n a => ?_⟩
  rw [← test Y q r n a,realized_iff_grade lim r U.recv a,realized_iff_grade lim r hp a,U.grade]

/-- Each natural degree is represented on a countable carrier. -/
theorem countable_tupleGrade_surjective (w : Stage) (small : w.ξ < ω₁)
    (lim : Order.IsSuccLimit w.ξ) (d : ℕ) :
    ∃ X : Scott.Model.{0}, Countable X.carrier ∧
      ∃ (p : X.carrier → Stamp) (r : Receiver w.ξ p) (n : ℕ) (a : Fin n → X.carrier),
        tupleGrade r a = d := by
  obtain ⟨U,cnt⟩ := countable_samples w small d
  obtain ⟨_,_,s,n,a,eq⟩ := tupleGrade_surjective w lim d
  obtain ⟨b,same⟩ := (realized_iff_grade lim s U.recv a).mpr (by rw [eq,U.grade])
  refine ⟨U.X,cnt,_,U.recv,n,b,?_⟩
  refine Eq.trans ?_ eq
  apply le_antisymm
  · apply (rkLe_iff w lim U.recv s b a).mp
    rintro X _ ⟨c,h⟩
    exact ⟨c,same.symm.trans h⟩
  · apply (rkLe_iff w lim s U.recv a b).mp
    rintro X _ ⟨c,h⟩
    exact ⟨c,same.trans h⟩

end VCSimpler.Reading
