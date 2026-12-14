module

public import VCSimpler.FO.ColourModels
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Nat.Pairing

/-! # A free colouring on the naturals with interleaved marker pairs -/

@[expose] public section

namespace VCSimpler.FO.ColourModels

open Colour Hue
variable {X I : Type} {T : Tests X}

namespace Generic

/-- Overwrite one vertex, retaining all other pairs. -/
def put (M : Diagram X ℕ) (n : ℕ) (x : X) (c : ℕ → Hue) : Diagram X ℕ where
  owner i := if i = n then x else M.owner i
  colour i j := if i = n then (if j = n then blank else c j)
    else if j = n then c i else M.colour i j
  diag i := by by_cases hi : i = n <;> simp [hi, M.diag]
  symm i j := by
    by_cases hi : i = n <;> by_cases hj : j = n <;> simp [hi, hj, M.symm i j]

variable {M : Diagram X ℕ} {n : ℕ} {x : X} {c : ℕ → Hue}

private theorem safe (h : Allowed T M)
    (new : ∀ k, 9 ≤ k → ∀ f, Copy (put M n x c).colour f → n ∈ Set.range f →
      T k ((put M n x c).owner ∘ f)) : Allowed T (put M n x c) := by
  intro k hk f hf
  by_cases hn : n ∈ Set.range f
  · exact new k hk f hf hn
  have ne (i) : f i ≠ n := fun e => hn ⟨i, e⟩
  have old : Copy M.colour f := ⟨hf.1, fun i j hij => by
    simpa [put, ne] using hf.2 i j hij⟩
  simpa [put, Function.comp_def, ne] using h k hk f old

/-- A blank row or a single marker edge cannot complete a pattern. -/
private theorem sparse (h : Allowed T M) (a : ℕ) (hc : ∀ j, j ≠ a → c j = blank) :
    Allowed T (put M n x c) := by
  apply safe h
  intro k hk f hf hn
  have two (i : Fin k) : f i = n ∨ f i = a := by
    by_cases hi : f i = n
    · exact .inl hi
    right
    by_contra ha
    exact no_cross hf hi (by simp [put, hi, hc _ ha]) ⟨⟨i, rfl⟩, hn⟩
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  let l : Fin k := ⟨2, by omega⟩
  have hij := hf.1.ne (show i ≠ j by simp [i, j])
  have hjl := hf.1.ne (show j ≠ l by simp [j, l])
  have hil := hf.1.ne (show i ≠ l by simp [i, l])
  have := two i
  have := two j
  have := two l
  omega

/-- A legal one-point request stays legal when all outsiders see blank. -/
theorem amalgamate (h : Allowed T M) {D : Diagram X (Option I)} (hd : Allowed T D)
    {b : I → ℕ} (lt : ∀ i, b i < n)
    (own : ∀ i, M.owner (b i) = D.owner (some i))
    (col : ∀ i j, M.colour (b i) (b j) = D.colour (some i) (some j))
    (row : ∀ i, c (b i) = D.colour none (some i))
    (out : ∀ j, j ∉ Set.range b → c j = blank) :
    Allowed T (put M n (D.owner none) c) := by
  let g (i : Option I) := i.elim n b
  let A := put M n (D.owner none) c
  have ne (i) := (lt i).ne
  have og (i) : A.owner (g i) = D.owner i := by
    cases i <;> simp [A, put, g, ne, own]
  have cg (i j) : A.colour (g i) (g j) = D.colour i j := by
    cases i <;> cases j <;> simp [A, put, g, ne, row, col, D.diag, D.symm none]
  apply safe h
  intro k hk f hf hn
  have sub : Set.range f ⊆ Set.range g := by
    rintro _ ⟨i, rfl⟩
    by_cases hi : f i = n
    · exact ⟨none, hi.symm⟩
    by_cases hi' : f i ∈ Set.range b
    · obtain ⟨j, hj⟩ := hi'
      exact ⟨some j, hj⟩
    exact (no_cross hf hi (by simp [put, hi, out _ hi']) ⟨⟨i, rfl⟩, hn⟩).elim
  obtain ⟨u, hu, rfl⟩ := hf.factor g (D := D.colour) (fun i j _ => cg i j) sub
  change T k (A.owner ∘ (g ∘ u))
  simpa only [Function.comp_def, og] using hd k hk u hu

private theorem bound [Finite I] (b : I → ℕ) : ∃ m, ∀ i, b i < m := by
  obtain ⟨m, hm⟩ := Finite.bddAbove_range b
  exact ⟨m + 1, fun i => Nat.lt_succ_of_le (hm ⟨i, rfl⟩)⟩

/-- Check only copies containing the vertex being installed. -/
def NewOK (T : Tests X) (D : Diagram X ℕ) (n : ℕ) : Prop :=
  ∀ k, 9 ≤ k → ∀ f, Copy D.colour f → n ∈ Set.range f → T k (D.owner ∘ f)

noncomputable def step (T : Tests X) (o : ℕ → X) (r : ℕ → ℕ → Hue)
    (n : ℕ) (M : Diagram X ℕ) : Diagram X ℕ := by
  classical
  exact put M n (o n) (if NewOK T (put M n (o n) (r n)) n then r n else fun _ => blank)

noncomputable def stages (T : Tests X) (o : ℕ → X) (r : ℕ → ℕ → Hue) : ℕ → Diagram X ℕ :=
  Nat.rec ⟨o, fun _ _ => blank, fun _ _ => rfl, fun _ => rfl⟩ (step T o r)

noncomputable def limit (T : Tests X) (o : ℕ → X) (r : ℕ → ℕ → Hue) : Diagram X ℕ where
  owner i := (stages T o r (i + 1)).owner i
  colour i j := (stages T o r (max i j + 1)).colour i j
  symm i j := by rw [max_comm, Diagram.symm]
  diag i := Diagram.diag _ i

/-- At stage n try the scheduled row, falling back to blank. Later
stages leave the entire prefix through n unchanged. -/
private theorem build (T : Tests X) (o : ℕ → X) (r : ℕ → ℕ → Hue) :
    let A := limit T o r
    Allowed T A ∧ (∀ n, A.owner n = o n) ∧
      ∀ n, ∃ M : Diagram X ℕ, Allowed T M ∧
        (∀ i < n, M.owner i = A.owner i) ∧
        (∀ i < n, ∀ j < n, M.colour i j = A.colour i j) ∧
        (Allowed T (put M n (o n) (r n)) → ∀ j < n, A.colour n j = r n j) := by
  classical
  let init : Diagram X ℕ := ⟨o, fun _ _ => blank, fun _ _ => rfl, fun _ => rfl⟩
  have start : Allowed T init := by
    intro k hk f hf
    let i : Fin k := ⟨0, by omega⟩
    let j : Fin k := ⟨1, by omega⟩
    have ne : i ≠ j := by simp [i, j]
    exact (ne ((pattern_blank_iff i j).mp (hf.2 i j ne).symm)).elim
  let S := stages T o r
  have ok (n) : Allowed T (S n) := by
    induction n with
    | zero => exact start
    | succ n ih =>
      change Allowed T (step T o r n (S n))
      unfold step
      split
      · exact safe ih (by assumption)
      · exact sparse ih 0 (fun _ _ => rfl)
  have stable {m n : ℕ} (h : m ≤ n) (i : ℕ) (hi : i < m) :
      (S n).owner i = (S m).owner i ∧
      ∀ j < m, (S n).colour i j = (S m).colour i j := by
    induction n, h using Nat.le_induction with
    | base => exact ⟨rfl, fun _ _ => rfl⟩
    | succ n hn ih =>
      change (step T o r n (S n)).owner i = _ ∧ ∀ j < m, (step T o r n (S n)).colour i j = _
      constructor
      · simpa [step, put, (hi.trans_le hn).ne] using ih.1
      · intro j hj
        simpa [step, put, (hi.trans_le hn).ne, (hj.trans_le hn).ne] using ih.2 j hj
  let A := limit T o r
  have own (n i) (hi : i < n) : (S n).owner i = A.owner i :=
    (stable hi i (Nat.lt_succ_self i)).1
  have col (n i) (hi : i < n) (j) (hj : j < n) : (S n).colour i j = A.colour i j :=
    (stable (show max i j + 1 ≤ n by omega) i (by omega)).2 j (by omega)
  refine ⟨?_, ?_, fun n => ⟨S n, ok n, own n, col n, ?_⟩⟩
  · intro k hk f hf
    obtain ⟨n, h⟩ := bound f
    rw [show A.owner ∘ f = (S n).owner ∘ f from funext fun i => (own n _ (h i)).symm]
    exact ok n k hk f ⟨hf.1, fun i j hij => (col n _ (h i) _ (h j)).trans (hf.2 i j hij)⟩
  · intro n
    change (step T o r n (S n)).owner n = _
    simp [step, put]
  · intro ha j hj
    rw [← col (n + 1) n (by omega) j (by omega)]
    change (step T o r n (S n)).colour n j = _
    have yes : NewOK T (put (S n) n (o n) (r n)) n := fun k hk f hf _ => ha k hk f hf
    simp only [step, ite_eq_left yes]
    simp [put, hj.ne]

private theorem schedule [Countable X] (x : X) :
    ∃ o : ℕ → X, ∃ rows : ℕ → Hue → ℕ → Hue,
      (∀ n a, ∃ m, ∀ j ≥ m, rows n a j = blank) ∧
      ∀ mark : ℕ → Hue, let r := fun n => rows n (mark (n / 3))
      (∀ y : X, ∀ c : ℕ → Hue, ∀ m : ℕ, (∀ j ≥ m, c j = blank) →
        ∃ n ≥ m, o n = y ∧ r n = c) ∧
      ∀ t : ℕ, o (3 * t + 1) = x ∧ o (3 * t + 2) = x ∧
        r (3 * t + 1) = (fun _ => blank) ∧
        r (3 * t + 2) = (fun j => if j = 3 * t + 1 then mark t else blank) := by
  let code : Hue → ℕ
    | blank => 0 | red => 1 | gray => 2
  have inj : Function.Injective code := by
    intro i j
    cases i <;> cases j <;> simp [code]
  let _ : Countable Hue := inj.countable
  let R := X × (Σ m : ℕ, Fin m → Hue)
  let _ : Nonempty R := ⟨⟨x, 0, fun _ => blank⟩⟩
  obtain ⟨s, hs⟩ := exists_surjective_nat R
  let q (n : ℕ) := s (Nat.unpair (n / 3)).1
  let o (n : ℕ) := if n % 3 = 0 then (q n).1 else x
  let r (n : ℕ) (a : Hue) (j : ℕ) := if n % 3 = 0 then
      if h : j < (q n).2.1 then (q n).2.2 ⟨j, h⟩ else blank
    else if n % 3 = 2 ∧ j = n - 1 then a else blank
  refine ⟨o, r, ?_, fun mark => ⟨?_, ?_⟩⟩
  · intro n a
    refine ⟨max (q n).2.1 n + 1, fun j hj => ?_⟩
    simp [r, show ¬ j < (q n).2.1 by omega, show j ≠ n - 1 by omega]
  · intro y c m hc
    obtain ⟨i, hi⟩ := hs ⟨y, m, fun j => c j⟩
    let n := 3 * Nat.pair i m
    have hn : n % 3 = 0 := by unfold n; omega
    have eq : q n = (⟨y, m, fun j => c j⟩ : R) := by
      unfold q
      rw [show n / 3 = Nat.pair i m by unfold n; omega, Nat.unpair_pair]
      exact hi
    refine ⟨n, by have := Nat.right_le_pair i m; unfold n; omega, by simp [o, hn, eq], ?_⟩
    funext j
    change r n (mark (n / 3)) j = c j
    unfold r
    rw [eq, ite_eq_left hn]
    split
    · rfl
    · rename_i h
      exact (hc j (le_of_not_gt h)).symm
  · intro t
    simp [o, r, show (3 * t + 1) % 3 = 1 by omega, show (3 * t + 2) % 3 = 2 by omega,
      show (3 * t + 2) / 3 = t by omega]

end Generic

open Generic

/-- One fixed enumeration works for all test and marker assignments. -/
theorem scheduled [Countable X] (x : X) :
    ∃ o : ℕ → X, ∃ rows : ℕ → Hue → ℕ → Hue,
      (∀ n a, ∃ m, ∀ j ≥ m, rows n a j = blank) ∧
      ∀ (T : Tests X) (mark : ℕ → Hue),
      let A := limit T o (fun n => rows n (mark (n / 3)))
      Allowed T A ∧ Extension T A ∧
      ∀ t : ℕ, A.owner (3 * t + 1) = x ∧ A.owner (3 * t + 2) = x ∧
        A.colour (3 * t + 2) (3 * t + 1) = mark t ∧
        ∀ j < 3 * t + 1, A.colour (3 * t + 1) j = blank ∧ A.colour (3 * t + 2) j = blank := by
  obtain ⟨o, rows, fin, spec⟩ := schedule x
  refine ⟨o, rows, fin, ?_⟩
  intro T mark
  let r := fun n => rows n (mark (n / 3))
  let A := limit T o r
  obtain ⟨hit, pairs⟩ := spec mark
  obtain ⟨ha, ao, stage⟩ := build T o r
  refine ⟨ha, ?_, ?_⟩
  · intro I _ D hd b hb own col
    let c := Function.extend b (fun i => D.colour none (some i)) (fun _ => blank)
    have row (i) : c (b i) = D.colour none (some i) := hb.extend_apply _ (fun _ => blank) i
    have out (j) (hj : j ∉ Set.range b) : c j = blank :=
      Function.extend_apply' _ (fun _ => blank) j hj
    obtain ⟨m, hm⟩ := bound b
    obtain ⟨n, hn, on, rn⟩ := hit (D.owner none) c m (fun j hj =>
      out j (by rintro ⟨i, rfl⟩; exact (hm i).not_ge hj))
    change r n = c at rn
    have lt (i) := (hm i).trans_le hn
    obtain ⟨M, h, mo, mc, run⟩ := stage n
    have ok : Allowed T (put M n (o n) (r n)) := by
      rw [on, rn]
      exact amalgamate h hd lt (fun i => (mo _ (lt i)).trans (own i))
        (fun i j => (mc _ (lt i) _ (lt j)).trans (col i j)) row out
    have edge (i) : A.colour n (b i) = D.colour none (some i) := by
      rw [run ok _ (lt i), rn, row]
    refine ⟨fun i => i.elim n b, ?_, fun _ => rfl, ?_, ?_⟩
    · rintro (_ | i) (_ | j) hij
      · rfl
      · exact ((lt j).ne hij.symm).elim
      · exact ((lt i).ne hij).elim
      · exact congrArg some (hb hij)
    · rintro (_ | i)
      · exact (ao n).trans on
      · exact own i
    · rintro (_ | i) (_ | j)
      · exact (A.diag n).trans (D.diag none).symm
      · exact edge j
      · exact (A.symm _ _).trans ((edge i).trans (D.symm _ _))
      · exact col i j
  · intro t
    obtain ⟨a, b, u, v⟩ := pairs t
    change r (3 * t + 1) = _ at u
    change r (3 * t + 2) = _ at v
    obtain ⟨_, h, _, _, first⟩ := stage (3 * t + 1)
    obtain ⟨_, h', _, _, second⟩ := stage (3 * t + 2)
    specialize first (sparse h 0 (by simp [u]))
    specialize second (sparse h' (3 * t + 1) (by intro j hj; simp [v, hj]))
    refine ⟨(ao _).trans a, (ao _).trans b, ?_, ?_⟩
    · rw [second _ (by omega), v]
      simp
    · intro j hj
      rw [first _ hj, second _ (by omega), u, v]
      simp [hj.ne]

/-- Every third position serves the dovetailed requests. The next two
positions carry an arbitrary prescribed edge and are blank to earlier blocks. -/
theorem exists_marked [Countable X] (T : Tests X) (x : X) (mark : ℕ → Hue) :
    ∃ A : Diagram X ℕ, Allowed T A ∧ Extension T A ∧
      ∀ t : ℕ, A.owner (3 * t + 1) = x ∧ A.owner (3 * t + 2) = x ∧
        A.colour (3 * t + 2) (3 * t + 1) = mark t ∧
        ∀ j < 3 * t + 1, A.colour (3 * t + 1) j = blank ∧ A.colour (3 * t + 2) j = blank := by
  obtain ⟨o, rows, _, spec⟩ := scheduled x
  exact ⟨_, spec T mark⟩

theorem exists_generic [Countable X] [Nonempty X] (T : Tests X) :
    ∃ A : Diagram X ℕ, Allowed T A ∧ Extension T A := by
  obtain ⟨A, h, ext, _⟩ := exists_marked T (Classical.arbitrary X) (fun _ => blank)
  exact ⟨A, h, ext⟩

end VCSimpler.FO.ColourModels
