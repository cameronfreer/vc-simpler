module

public import VCSimpler.Degrees

/-! # A rigidity criterion for unions of pointed primes

Only the maps into the union are needed. Their images can overlap
arbitrarily provided they cover each point at arbitrarily high grades.
-/

@[expose] public section

namespace VCSimpler.Reading

open Chart Context Coding TauCeti Ordinal

variable {M N : Type*} [chartLanguage.Structure M] [chartLanguage.Structure N]
  {ξ : Ordinal.{0}} {l : M → Stamp} {k : N → Stamp}

/-- A flat determining chart gives the same constant on every larger chart. -/
theorem Context.flat_cover (r : Receiver ξ l) (A : Context ξ l)
    (det : Determines l (Set.range A.point) ξ) (flat : A.chart.Flat) (x : M) :
    ∃ (C : Context ξ l) (i : Fin C.size),
      C.point i = x ∧ C.chart.Flat ∧ C.topGrade = A.topGrade := by
  let := directed r.1
  obtain ⟨B,h⟩ := exists_cover r.1 (fun _ : Unit => x)
  obtain ⟨C,a,b⟩ := exists_ge_ge A B
  obtain ⟨i,hi⟩ := b (h ⟨(),rfl⟩)
  have emb := chart_embeds r.1 a
  have m := det _ C.chart C.point C.occurs a
  rw [indices_inclusion r.1 a] at m
  refine ⟨C,i,hi,(emb.fixed_flat ?_).mp flat,(emb.fixed_grade ?_).symm⟩ <;>
    simpa only [Chart.Fixed,Chart.carrier,Finset.map_eq_image] using! m

/-- Every flat determining source forces its grade at every surviving image point. -/
theorem flat_image (r : Receiver ξ l) (s : Receiver ξ k) (A : Context ξ l)
    (det : Determines l (Set.range A.point) ξ) (flat : A.chart.Flat)
    (f : M → N) (pres : ∀ n (a : Fin n → M), BFEquiv (L := chartLanguage) ξ n a (f ∘ a))
    (x : M) : (A.topGrade : ℕ∞) ≤ gradeBound ξ k ∧
      (k (f x) = none → (A.topGrade : ℕ∞) ≤ limiting ξ k (f x)) := by
  obtain ⟨C,i,rfl,fc,hc⟩ := A.flat_cover r det flat x
  let D : Context ξ k := ⟨_,C.chart,f ∘ C.point,(depth_iff r s C.occurs).mp (pres _ _)⟩
  rw [← hc]
  refine ⟨D.grade_le_bound,fun top => ?_⟩
  have hi := mem_finalTop.mpr ((D.occurs.2 i).symm.trans top)
  refine le_trans ?_ (le_iSup (fun E : Context ξ k => E.localOffset (D.point i)) D)
  rw [D.local_point s.1,show D.chart.tables.row (finalTop D.chart.label) i = C.topGrade from fc i hi]

/-- In particular a union of an elementary chain with cofinally many
pointed primes of unbounded grades is the unbounded generic. -/
theorem generic_of_pointed_cover [Nonempty N] (s : Receiver ξ k)
    (S : ℕ → Scott.Model.{0}) (p : ∀ i, (S i).carrier → Stamp)
    (r : ∀ i, Receiver ξ (p i)) (f : ∀ i, (S i).carrier → N)
    (pres : ∀ i n (a : Fin n → (S i).carrier),
      BFEquiv (L := chartLanguage) ξ n a (f i ∘ a))
    (cover : ∀ y : N, ∀ j : ℕ, ∃ (i : ℕ) (A : Context ξ (p i)),
      Determines (p i) (Set.range A.point) ξ ∧ A.chart.Flat ∧ j ≤ A.topGrade ∧ y ∈ Set.range (f i)) :
    gradeBound ξ k = ⊤ ∧ ¬ Reaches N (Order.succ ξ) ∧ ExactAbove k ∅ (boundedClass ξ ⊤) := by
  have high (y : N) (j : ℕ) : (j : ℕ∞) ≤ gradeBound ξ k ∧
      (k y = none → (j : ℕ∞) ≤ limiting ξ k y) := by
    obtain ⟨i,A,det,flat,le,x,rfl⟩ := cover y j
    obtain ⟨bound,offset⟩ := flat_image (r i) s A det flat (f i) (pres i) x
    have hj := ENat.natCast_le_natCast.mpr le
    exact ⟨hj.trans bound,fun hy => hj.trans (offset hy)⟩
  have full (z : ℕ∞) (h : ∀ j : ℕ, (j : ℕ∞) ≤ z) : z = ⊤ := by
    cases z using ENat.recTopCoe with
    | top => rfl
    | coe n => exact False.elim (Nat.not_succ_le_self n (ENat.natCast_le_natCast.mp (h (n+1))))
  obtain ⟨y⟩ := ‹Nonempty N›
  have bound := full _ fun j => (high y j).1
  have stop : ¬ Reaches N (Order.succ ξ) := by
    intro cont
    obtain ⟨x,hx,_,finite⟩ := (reaches_succ_iff s).mp cont 0
    exact finite.ne (full _ fun j => (high x j).2 hx)
  refine ⟨bound,stop,?_⟩
  rw [← bound]
  apply terminal_exact s stop
  intro A det
  exact (ENat.natCast_lt_top A.topGrade).ne ((A.determining_grade s.1 det).symm.trans bound)

end VCSimpler.Reading
