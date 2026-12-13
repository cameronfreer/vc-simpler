module

public import VCSimpler.Age
public import VCSimpler.SingleTest
public import VCSimpler.Exactness
public import TauCeti.ModelTheory.Scott.Rank

/-! # Terminal receivers stabilize and successor stages split singleton types -/

@[expose] public section

namespace VCSimpler.Reading

open TauCeti Ordinal Set Coding

section
universe u
variable {M N : Type u} [chartLanguage.Structure M] [chartLanguage.Structure N]
  {ξ : Ordinal.{0}} {l : M → Stamp} {k : N → Stamp}

/-- A *single point* tests every finite rooted request, even at a successor stage. -/
theorem lists_equal {n} {xs : Fin n → M} {ys : Fin n → N}
    (r : Receiver ξ l) (s : Receiver ξ k)
    (bf : BFEquiv (L := chartLanguage) (ξ + 1) n xs ys)
    {m} {A : Chart (Fin n) ξ} (o : Occurs l A xs) {D : Chart (Fin (n+m)) ξ}
    (hd : A.Embeds D (Fin.castAddEmb m)) :
    (∃ a, Occurs l D (Fin.append xs a)) ↔ ∃ b, Occurs k D (Fin.append ys b) := by
  have other := (depth_iff r s o).mp (bf.mono le_self_add)
  by_cases h : D.Fixed (Fin.castAddEmb m)
  · exact iff_of_true (r.one.finite r.1 hd (fun _ => h) le_top o)
      (s.one.finite s.1 hd (fun _ => h) le_top other)
  obtain ⟨P,_,_,test⟩ := single_test hd h
  rw [test M l xs r o,test N k ys s other]
  have go {U V : Type u} [chartLanguage.Structure U] [chartLanguage.Structure V]
      {p : U → Stamp} {q : V → Stamp} {v : Fin n → U} {w : Fin n → V}
      (i : Receiver ξ p) (j : Receiver ξ q)
      (h : BFEquiv (L := chartLanguage) (ξ + 1) n v w)
      (a : Fin 1 → U) (z : Occurs p P (Fin.append v a)) : ∃ b, Occurs q P (Fin.append w b) := by
    obtain ⟨b,hb⟩ := BFEquiv.exists_bfEquiv_append (β := ξ) 1 (by simpa only [Nat.cast_one] using h) a
    exact ⟨b,(depth_iff i j z).mp hb⟩
  exact ⟨fun ⟨a,z⟩ => go r s bf a z,fun ⟨b,z⟩ => go s r bf.symm b z⟩

open Chart Context in
theorem transfer_one {n} {xs : Fin n → M} {ys : Fin n → N} {A : Chart (Fin n) ξ}
    (r : Receiver ξ l) (s : Receiver ξ k) (o : Occurs l A xs)
    (bf : BFEquiv (L := chartLanguage) (ξ + 1) n xs ys) (h : Determines l (range xs) ξ) :
    Determines k (range ys) ξ := by
  intro m D zs od sub
  let R : Context ξ k := ⟨_,A,ys,(depth_iff r s o).mp (bf.mono le_self_add)⟩
  let C : Context ξ k := ⟨_,D,zs,od⟩
  have rc : R ≤ C := sub
  let f : Fin n ↪ Fin m := ⟨inclusion rc,(chart_fits s.1 rc).1⟩
  obtain ⟨p,e,eq⟩ := enumerate_node f
  have size : n+p = m := by simpa using Fintype.card_congr e
  subst m
  let E := D.reindex e
  have he : E.Embeds D e.toEmbedding := D.reindex_embeds e
  have emb : A.Embeds E (Fin.castAddEmb p) := by
    have a : A.Embeds D f := chart_embeds s.1 rc
    have t := a.comp (Embeds.inverse e he)
    rwa [show f.trans e.symm.toEmbedding = Fin.castAddEmb p from
      Function.Embedding.ext fun i => e.symm_apply_eq.mpr (eq i).symm] at t
  have tuple : Fin.append ys (zs ∘ e ∘ Fin.natAdd n) = zs ∘ e := by
    funext i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left,Function.comp_apply,eq]; exact (point_inclusion rc i).symm
    | right i => rw [Fin.append_right]; rfl
  have copy := (lists_equal r s bf o emb).mpr ⟨_,tuple ▸ od.pull s.1 he⟩
  have fixed := (r.tests emb o copy).2.2 h
  have d := he.fixed_comp.mpr ⟨D.fixed_onto e.toEmbedding,fixed⟩
  rw [show (Fin.castAddEmb p).trans e.toEmbedding = f from Function.Embedding.ext eq] at d
  erw [indices_inclusion s.1 rc]
  simpa only [Fixed,carrier,Finset.map_eq_image] using! d

end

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

theorem Determines.larger {U V : Set M} (h : Determines l U ξ) (sub : U ⊆ V) : Determines l V ξ := by
  intro n D xs o incl
  exact (h _ D xs o (sub.trans incl)).mono fun _ i => mem_indices.mpr (sub (mem_indices.mp i))

theorem terminal_stable (rec : Receiver ξ l) (terminal : ¬ Reaches M (Order.succ ξ)) :
    SelfStabilizesCompletely (L := chartLanguage) M (ξ + ω) := by
  rw [selfStabilizesCompletely_def]
  intro n a b
  refine ⟨fun bf => ?_,fun bf => bf.mono (le_self_add)⟩
  obtain ⟨s,key⟩ := terminal_key rec terminal
  suffices step : ∀ (seed : Set M) (P : RequestClass ξ), ExactAbove l seed P →
      (∀ m (C : Chart (Fin m) ξ) (xs ys : Fin m → M), Occurs l C xs → seed ⊆ range xs →
        BFEquiv (L := chartLanguage) (ξ + 1) m xs ys → ExactAbove l (range ys) P) →
      seed.Finite → BFEquiv (L := chartLanguage) (ξ + ω + 1) n a b by
    rcases s with ⟨_,C⟩ | K
    · obtain ⟨xs,_,det⟩ := key
      exact step _ _ (exact_above_determining rec det) (fun _ _ _ _ o sub h =>
        exact_above_determining rec (transfer_one rec rec o h (det.larger sub))) (finite_range _)
    · exact step ∅ (boundedClass ξ K) key (fun _ _ _ _ _ _ _ m A xs o _ =>
        (show ExactAbove l ∅ (boundedClass ξ K) from key) m A xs o (empty_subset _)) finite_empty
  intro seed P above transfer fin
  let := fin.fintype
  obtain ⟨m,D,xs,g,diag,eq⟩ := common_cover rec.1 (Sum.elim a (Subtype.val : seed → M))
  have incl : seed ⊆ range xs := fun x hx => ⟨g (.inr ⟨x,hx⟩),congrFun eq (.inr ⟨x,hx⟩)⟩
  let C := rec.1.namedChart D xs (names_self diag)
  have src : Occurs l C xs := ⟨names_self diag,fun _ => rfl⟩
  have root : xs ∘ (g ∘ Sum.inl) = a := funext fun i => congrFun eq (.inl i)
  have budget : ξ + 1 + (m : Ordinal) ≤ ξ + ω := by
    rw [add_assoc]
    exact add_le_add_right (by simpa using (natCast_lt_omega0 (1+m)).le) ξ
  obtain ⟨ys,h,he⟩ := extend_cover (ξ := ξ + 1) (bf.mono budget) xs _ root
  have dst := (depth_iff rec rec src).mp (h.mono le_self_add)
  have both := (compare_exact_above rec.1 rec.1 above (transfer _ C _ _ src incl h) C xs ys src dst incl
    (Subset.refl _)).2 (ξ + ω + 1)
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
name a determining root and the one move needed to transfer it. This includes ω₁ and the computable ordinal cuts. -/
theorem reaches_cut_iff {δ : Ordinal.{0}} (closed : ∀ α < δ, α + ω < δ)
    (base : Reaches M 0) : Reaches M δ ↔
      ∀ ξ < δ, ¬ SelfStabilizesCompletely (L := chartLanguage) M ξ := by
  refine ⟨fun h _ lt => successor_unstable (h.below (Order.succ_le_of_lt lt)), fun never => ?_⟩
  apply base.to_cut
  rintro ξ lt ⟨l,rec⟩
  by_contra miss
  exact never _ (closed _ lt) (terminal_stable rec miss)

theorem reaches_iff_unstable (base : Reaches M 0) :
    Reaches M ω₁ ↔ ∀ ξ < (ω₁ : Ordinal.{0}), ¬ SelfStabilizesCompletely (L := chartLanguage) M ξ :=
  reaches_cut_iff (fun _ lt => isPrincipal_add_omega 1 lt omega0_lt_omega_one) base

end VCSimpler.Reading
