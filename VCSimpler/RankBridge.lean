module

public import VCSimpler.Age
public import VCSimpler.Exactness
public import TauCeti.ModelTheory.Scott.Rank

/-! # Terminal receivers stabilize and successor stages split singleton types -/

@[expose] public section

namespace VCSimpler.Reading

open TauCeti Ordinal Set Coding

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

theorem extend_cover {N : Type*} [chartLanguage.Structure N] {m n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : BFEquiv (L := chartLanguage) (ξ + m) n a b)
    (xs : Fin m → M) (f : Fin n → Fin m) (eq : xs ∘ f = a) :
    ∃ ys, BFEquiv (L := chartLanguage) ξ m xs ys ∧ ys ∘ f = b := by
  obtain ⟨ys,hs⟩ := BFEquiv.exists_bfEquiv_append m h xs
  refine ⟨ys,?_,funext fun i => ?_⟩
  · simpa [Function.comp_def] using hs.comp (Fin.natAdd n)
  · have same := BFEquiv.zero.mp (hs.mono bot_le)
    have := same.holds (.eq (Fin.natAdd n (f i)) (Fin.castAdd m i))
    simpa using this.mp (by simpa using congrFun eq i)

theorem extend_at_limit {N : Type*} [chartLanguage.Structure N] {m n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : BFEquiv (L := chartLanguage) (ξ + ω) n a b)
    (xs : Fin m → M) (f : Fin n → Fin m) (eq : xs ∘ f = a) :
    ∃ ys, BFEquiv (L := chartLanguage) ξ m xs ys ∧ ys ∘ f = b :=
  extend_cover (h.mono (add_le_add_right (natCast_lt_omega0 m).le ξ)) xs f eq

theorem Determines.larger {U V : Set M} (h : Determines l U ξ) (sub : U ⊆ V) : Determines l V ξ := by
  intro n D xs o incl
  exact (h _ D xs o (sub.trans incl)).mono fun _ i => mem_indices.mpr (sub (mem_indices.mp i))

/-- A further finite cover detects any failure of the determining property. -/
theorem Determines.transfer {N : Type*} [chartLanguage.Structure N] {k : N → Stamp}
    {n} {a : Fin n → M} {b : Fin n → N} (u : Receiver ξ l) (v : Receiver ξ k)
    (h : Determines l (range a) ξ) (bf : BFEquiv (L := chartLanguage) (ξ + ω) n a b) :
    Determines k (range b) ξ := by
  intro m D ys occ sub
  choose f hf using fun i => sub (mem_range_self i)
  obtain ⟨xs,matchD,eq⟩ := extend_at_limit bf.symm ys f (funext hf)
  have other := (depth_iff v u occ).mp matchD
  have same : indices xs (range a) = indices ys (range b) := by
    ext i
    simp only [mem_indices,← eq,← show ys ∘ f = b from funext hf,mem_range,Function.comp_apply]
    exact exists_congr fun j => by simpa using (BFEquiv.zero.mp (matchD.symm.mono bot_le)).holds (.eq (f j) i)
  rw [← same]
  exact h _ D xs other (eq ▸ range_comp_subset_range ..)

theorem terminal_stable (rec : Receiver ξ l) (terminal : ¬ Reaches M (Order.succ ξ)) :
    SelfStabilizesCompletely (L := chartLanguage) M (ξ + ω + ω) := by
  rw [selfStabilizesCompletely_def]
  intro n a b
  refine ⟨fun bf => ?_,fun bf => bf.mono (le_self_add)⟩
  obtain ⟨s,key⟩ := terminal_key rec terminal
  suffices step : ∀ (seed : Set M) (P : RequestClass ξ), ExactAbove l seed P →
      (∀ m (xs ys : Fin m → M), seed ⊆ range xs →
        BFEquiv (L := chartLanguage) (ξ + ω) m xs ys → ExactAbove l (range ys) P) →
      seed.Finite → BFEquiv (L := chartLanguage) (ξ + ω + ω + 1) n a b by
    rcases s with ⟨_,C⟩ | K
    · obtain ⟨xs,_,det⟩ := key
      exact step _ _ (exact_above_determining rec det) (fun _ _ _ sub h =>
        exact_above_determining rec ((det.larger sub).transfer rec rec h)) (finite_range _)
    · exact step ∅ (boundedClass ξ K) key (fun _ _ _ _ _ m A xs o _ =>
        (show ExactAbove l ∅ (boundedClass ξ K) from key) m A xs o (empty_subset _)) finite_empty
  intro seed P above transfer fin
  let := fin.fintype
  obtain ⟨m,D,xs,g,diag,eq⟩ := common_cover rec.1 (Sum.elim a (Subtype.val : seed → M))
  have incl : seed ⊆ range xs := fun x hx => ⟨g (.inr ⟨x,hx⟩),congrFun eq (.inr ⟨x,hx⟩)⟩
  let C := rec.1.namedChart D xs (names_self diag)
  have src : Occurs l C xs := ⟨names_self diag,fun _ => rfl⟩
  have root : xs ∘ (g ∘ Sum.inl) = a := funext fun i => congrFun eq (.inl i)
  obtain ⟨ys,h,he⟩ := extend_at_limit bf xs _ root
  have dst := (depth_iff rec rec src).mp (h.mono le_self_add)
  have both := (compare_exact_above rec.1 rec.1 above (transfer _ _ _ incl h) C xs ys src dst incl
    (Subset.refl _)).2 (ξ + ω + ω + 1)
  rw [← root,← he]
  exact both.comp _

/-- A first departure misses a pair of larger weight. Stabilization would
transport every such pair to the departing point. -/
theorem successor_unstable (h : Reaches M (Order.succ ξ)) :
    ¬ SelfStabilizesCompletely (L := chartLanguage) M ξ := by
  obtain ⟨k,rec⟩ := h
  intro stable
  obtain ⟨x,hx⟩ := successor_departs rec 1
  have present : (k x).Present ξ := by rw [hx]; exact le_rfl
  have u := receiver_project rec (Order.le_succ ξ)
  obtain ⟨A,o⟩ := singleton_occurs u.1 x
  let d : ℕ+ := ⟨A.topGrade+2,Nat.succ_pos _⟩
  obtain ⟨P,e,top,grade,flat,_⟩ := Chart.uniform_extension A d (Nat.le_add_right ..)
  have left : P.label 0 = none :=
    (e.label 0).symm.trans ((o.2 0).symm.trans (Stamp.project_eq_none.mpr present))
  have allowed : (P.topGrade : ℕ∞) ≤ Context.gradeBound ξ (fun x => (k x).project ξ) := by
    rw [successor_unbounded rec (fun _ => rfl)]; exact le_top
  have occurs := (u.generic_of_stable stable _ A _ o (empty_subset _) 1 P e.fits e.label).mpr allowed
  have pair := probe_of_pair left top (show 2 ≤ P.topGrade by rw [grade]; exact Nat.le_add_left ..) flat occurs
  have ge := (probe_iff rec present 2).mp pair
  simp [hx,Stamp.offset] at ge

/-- A cut closed under addition of ω absorbs the finite covers used to
transfer a determining root. This includes ω₁ and the computable ordinal cuts. -/
theorem reaches_cut_iff {δ : Ordinal.{0}} (closed : ∀ α < δ, α + ω < δ)
    (base : Reaches M 0) : Reaches M δ ↔
      ∀ ξ < δ, ¬ SelfStabilizesCompletely (L := chartLanguage) M ξ := by
  refine ⟨fun h _ lt => successor_unstable (h.below (Order.succ_le_of_lt lt)), fun never => ?_⟩
  apply base.to_cut
  rintro ξ lt ⟨l,rec⟩
  by_contra miss
  exact never _ (closed _ (closed _ lt)) (terminal_stable rec miss)

theorem reaches_iff_unstable (base : Reaches M 0) :
    Reaches M ω₁ ↔ ∀ ξ < (ω₁ : Ordinal.{0}), ¬ SelfStabilizesCompletely (L := chartLanguage) M ξ :=
  reaches_cut_iff (fun _ lt => isPrincipal_add_omega 1 lt omega0_lt_omega_one) base

end VCSimpler.Reading
