module

public import VCSimpler.FO.DiamondTests
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Nat.Pairing

/-! # Existence of the directed diagram over a countable base -/

@[expose] public section

namespace VCSimpler.FO.Diamond

variable {X I : Type} {T : Tests X}

namespace Generic

abbrev Row := Finset ℕ × Finset ℕ

/-- Prescribe the outgoing and incoming arrows at n. -/
def put (M : Diagram X ℕ) (n : ℕ) (r : Row) : Diagram X ℕ where
  baseOf := M.baseOf
  arrow i j := if i = n then j ≠ n ∧ j ∈ r.1 else if j = n then i ∈ r.2 else M.arrow i j
  irrefl i := by by_cases h : i = n <;> simp [h, M.irrefl]

/-- Blanks off the finite diagram exclude every unintended pattern through n. -/
theorem attach {M : Diagram X ℕ} {D : Diagram X (Option I)} {r : Row}
    {n : ℕ} {b : I → ℕ} (h : Allowed T M) (hd : Allowed T D)
    (base : M.baseOf n = D.baseOf none) (lt : ∀ i, b i < n)
    (own : ∀ i, M.baseOf (b i) = D.baseOf (some i))
    (ar : ∀ i j, M.arrow (b i) (b j) = D.arrow (some i) (some j))
    (row : ∀ i, b i ∈ r.1 ↔ D.arrow none (some i))
    (col : ∀ i, b i ∈ r.2 ↔ D.arrow (some i) none)
    (blank : ∀ j, j ∉ Set.range b → j ∉ r.1 ∧ j ∉ r.2) :
    Allowed T (put M n r) := by
  let A := put M n r
  let g (i : Option I) := i.elim n b
  have ne (i) := (lt i).ne
  have baseG (i) : A.baseOf (g i) = D.baseOf i := by
    cases i <;> simp [A, put, g, base, own]
  have arrG (i j) : A.arrow (g i) (g j) = D.arrow i j := by
    cases i <;> cases j <;> simp [A, put, g, ne, row, col, ar, D.irrefl]
  intro k hk f hf
  by_cases hn : n ∈ Set.range f
  · have sub (i) : ∃ j, g j = f i := by
      by_cases hi : f i = n
      · exact ⟨none, hi.symm⟩
      by_cases hb : f i ∈ Set.range b
      · obtain ⟨j,hj⟩ := hb
        exact ⟨some j, hj⟩
      let e : Cycle.arc k ↪r A.arrow := ⟨⟨f,hf.1⟩, fun {i j} => hf.2 i j⟩
      obtain ⟨p,q⟩ := blank _ hb
      exact (Cycle.no_cross e hi (by simp [A, put, hi, q])
        (by simp [A, put, p]) ⟨⟨i,rfl⟩, hn⟩).elim
    choose u hu using sub
    have eq : D.baseOf ∘ u = A.baseOf ∘ f := funext fun i => by
      change D.baseOf (u i) = A.baseOf (f i)
      rw [← baseG, hu]
    have copy : Copy D.arrow u := by
      refine ⟨?_, ?_⟩
      · intro i j he
        exact hf.1 ((hu i).symm.trans ((congrArg g he).trans (hu j)))
      · intro i j
        rw [← arrG, hu, hu]
        exact hf.2 i j
    simpa only [eq] using hd k hk u copy
  · have nf (i) : f i ≠ n := fun eq => hn ⟨i, eq⟩
    exact h k hk f ⟨hf.1, fun i j => by simpa [put,nf] using hf.2 i j⟩

variable (T) (o : ℕ → X) (r : ℕ → Row)

noncomputable def step (n : ℕ) (M : Diagram X ℕ) : Diagram X ℕ := by
  classical
  exact if Allowed T (put M n (r n)) then put M n (r n) else M

noncomputable def stages : ℕ → Diagram X ℕ :=
  Nat.rec ⟨o,fun _ _ => False,fun _ => id⟩ (step T r)

noncomputable def limit : Diagram X ℕ where
  baseOf := o
  arrow i j := (stages T o r (max i j + 1)).arrow i j
  irrefl i := Diagram.irrefl _ i

private theorem bound [Finite I] (b : I → ℕ) : ∃ m, ∀ i, b i < m := by
  obtain ⟨m, hm⟩ := Finite.bddAbove_range b
  exact ⟨m + 1, fun i => Nat.lt_succ_of_le (hm ⟨i, rfl⟩)⟩

theorem build :
    let A := limit T o r
    Allowed T A ∧ ∀ n, ∃ M : Diagram X ℕ, Allowed T M ∧ M.baseOf = o ∧
      (∀ i < n, ∀ j < n, M.arrow i j = A.arrow i j) ∧
      (Allowed T (put M n (r n)) → ∀ j < n,
        (A.arrow n j ↔ j ∈ (r n).1) ∧ (A.arrow j n ↔ j ∈ (r n).2)) := by
  classical
  let S := stages T o r
  let A := limit T o r
  have ok (n) : Allowed T (S n) ∧ (S n).baseOf = o := by
    induction n with
    | zero =>
      refine ⟨?_, rfl⟩
      intro k hk f hf
      let i : Fin k := ⟨0, by omega⟩
      let j : Fin k := ⟨1, by omega⟩
      exact ((hf.2 i j).mpr (by simp [Cycle.arc, i, j])).elim
    | succ n ih =>
      change Allowed T (step T r n (S n)) ∧ (step T r n (S n)).baseOf = o
      unfold step
      split
      · exact ⟨by assumption, ih.2⟩
      · exact ih
  have stable {m n : ℕ} (h : m ≤ n) (i j) (hi : i < m) (hj : j < m) :
      (S n).arrow i j = (S m).arrow i j := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      change (step T r n (S n)).arrow i j = _
      unfold step
      split
      · simpa [put, (hi.trans_le hn).ne, (hj.trans_le hn).ne] using ih
      · exact ih
  have ar (n i) (hi : i < n) (j) (hj : j < n) : (S n).arrow i j = A.arrow i j :=
    stable (show max i j + 1 ≤ n by omega) i j (by omega) (by omega)
  refine ⟨?_, fun n => ⟨S n, (ok n).1, (ok n).2, ar n, ?_⟩⟩
  · intro k hk f hf
    obtain ⟨n,h⟩ := bound f
    have copy : Copy (S n).arrow f := ⟨hf.1, fun i j => by
      rw [ar n _ (h i) _ (h j)]
      exact hf.2 i j⟩
    simpa only [limit,(ok n).2] using (ok n).1 k hk f copy
  · intro ha j hj
    rw [← ar (n+1) n (by omega) j (by omega), ← ar (n+1) j (by omega) n (by omega)]
    have eq : S (n+1) = put (S n) n (r n) := by
      change step T r n (S n) = _
      simp only [step, ite_eq_left ha]
    simp [eq, put, hj.ne]

end Generic

open Generic

/-- For every countable nonempty base, there is a countable directed
diagram in which exactly the designated tests hold, with one-point extension. -/
theorem exists_generic [Countable X] [Nonempty X] (T : Tests X) :
    ∃ M : Diagram X ℕ, Allowed T M ∧ Extension T M := by
  classical
  obtain ⟨s,hs⟩ := exists_surjective_nat (X × Row)
  let o (n : ℕ) := (s (Nat.unpair n).1).1
  let r (n : ℕ) := (s (Nat.unpair n).1).2
  let A := limit T o r
  obtain ⟨ha,stage⟩ := build T o r
  refine ⟨A,ha,?_⟩
  intro I _ D hd b hb own ar
  let _ := Fintype.ofFinite I
  let c : Row := ((Finset.univ.filter (fun i => D.arrow none (some i))).image b,
    (Finset.univ.filter (fun i => D.arrow (some i) none)).image b)
  have row (i) : b i ∈ c.1 ↔ D.arrow none (some i) := by simp [c, hb.eq_iff]
  have col (i) : b i ∈ c.2 ↔ D.arrow (some i) none := by simp [c, hb.eq_iff]
  have blank (j) (hj : j ∉ Set.range b) : j ∉ c.1 ∧ j ∉ c.2 := by
    simp [c, show ∀ i, b i ≠ j from fun i h => hj ⟨i,h⟩]
  obtain ⟨m, hm⟩ := bound b
  obtain ⟨i,hi⟩ := hs (D.baseOf none,c)
  let n := Nat.pair i m
  have base : o n = D.baseOf none := by simp [o,n,hi]
  have rn : r n = c := by simp [r,n,hi]
  have lt (j) := (hm j).trans_le (Nat.right_le_pair i m)
  obtain ⟨M,h,ho,he,run⟩ := stage n
  have ok : Allowed T (put M n (r n)) := by
    rw [rn]
    exact attach h hd (by rw [ho,base]) lt (fun j => by rw [ho]; exact own j)
      (fun j k => (he _ (lt j) _ (lt k)).trans (ar j k)) row col blank
  refine ⟨fun j => j.elim n b, ?_, fun _ => rfl, ?_, ?_⟩
  · rintro (_ | j) (_ | k) eq
    · rfl
    · exact ((lt k).ne eq.symm).elim
    · exact ((lt j).ne eq).elim
    · exact congrArg some (hb eq)
  · rintro (_ | j)
    · exact base
    · exact own j
  · rintro (_ | j) (_ | k)
    · exact propext (iff_of_false (A.irrefl _) (D.irrefl _))
    · exact propext ((run ok _ (lt k)).1.trans (by rw [rn]; exact row k))
    · exact propext ((run ok _ (lt j)).2.trans (by rw [rn]; exact col j))
    · exact ar j k

variable {X' Y Z : Type} {U : Tests X'} {M : Diagram X Y} {N : Diagram X' Z}

/-- A graph embedding carries every witnessed test to the corresponding
tuple of base vertices. This applies to negative as well as positive tests. -/
theorem map_tests (ext : Extension T M) (h : Allowed U N) (ext' : Extension U N)
    (F : M.graph.Adj ↪r N.graph.Adj) (e : X → X')
    (he : ∀ x, F (.base x) = .base (e x))
    (k : ℕ) (hk : 4 ≤ k) (v : Fin k → X) (hv : T k v) : U k (e ∘ v) := by
  obtain ⟨g,hbase,_,har⟩ := M.decode (rich ext) (rich ext') F
  obtain ⟨f,hf,ho,harr,_⟩ := Match.embedding (pattern_allowed hv) (.refl T) ext (.empty _ _ _)
  have copy : Copy N.arrow (g ∘ f) :=
    ⟨g.injective.comp hf, fun i j => (har _ _).trans (Iff.of_eq (harr i j))⟩
  have eq : N.baseOf ∘ (g ∘ f) = e ∘ v := by
    funext i
    have b := Vertex.base.inj ((hbase (f i)).symm.trans (he _))
    exact b.trans (congrArg e (ho i))
  rw [← eq]
  exact h k hk _ copy

/-- The graph isomorphisms induce exactly the bijections of base vertices
which respect the tables of tests. -/
theorem iso_iff [Countable Y] [Countable Z] (h : Allowed T M) (ext : Extension T M)
    (h' : Allowed U N) (ext' : Extension U N) :
    Nonempty (M.graph.Adj ≃r N.graph.Adj) ↔ ∃ e : X ≃ X', Respects T U e := by
  constructor
  · rintro ⟨F⟩
    have image {A B C D : Type} (P : Diagram A B) (Q : Diagram C D)
        (hp : P.Rich) (hq : Q.Rich) (G : P.graph.Adj ≃r Q.graph.Adj) (a : A) :
        ∃ c, G (.base a) = .base c := by
      obtain ⟨b,c,d,hn⟩ := (P.base_iff hp _).mpr ⟨a,rfl⟩
      exact (Q.base_iff hq _).mp ⟨_,_,_,hn.map G.toRelEmbedding⟩
    choose f hf using image M N (rich ext) (rich ext') F
    choose g hg using image N M (rich ext') (rich ext) F.symm
    let e : X ≃ X' := ⟨f,g,fun x => Vertex.base.inj (by
      rw [← hg, ← hf, RelIso.symm_apply_apply]), fun x => Vertex.base.inj (by
      rw [← hf, ← hg, RelIso.apply_symm_apply])⟩
    refine ⟨e, fun k hk v => ⟨map_tests ext h' ext' F.toRelEmbedding e hf k hk v, ?_⟩⟩
    intro hv
    simpa [Function.comp_def] using
      map_tests ext' h ext F.symm.toRelEmbedding e.symm hg k hk (e ∘ v) hv
  · rintro ⟨e,he⟩
    obtain ⟨F,_⟩ := lift_iso h h' he ext ext' (.empty M N e)
    exact ⟨F⟩

end VCSimpler.FO.Diamond
