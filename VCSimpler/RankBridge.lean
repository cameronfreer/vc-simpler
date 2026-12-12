module

public import VCSimpler.TerminalTag
public import VCSimpler.Exactness
public import TauCeti.ModelTheory.Scott.Rank

/-! # Terminal receivers stabilize and successor stages split singleton types -/

@[expose] public section

namespace VCSimpler.Reading

open TauCeti Ordinal Set Coding

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

theorem extend_cover {m n : ℕ} {a b : Fin n → M}
    (h : BFEquiv (L := chartLanguage) (ξ + m) n a b)
    (xs : Fin m → M) (f : Fin n → Fin m) (eq : xs ∘ f = a) :
    ∃ ys, BFEquiv (L := chartLanguage) ξ m xs ys ∧ ys ∘ f = b := by
  obtain ⟨ys,hs⟩ := BFEquiv.exists_bfEquiv_append m h xs
  refine ⟨ys,?_,funext fun i => ?_⟩
  · simpa [Function.comp_def] using hs.comp (Fin.natAdd n)
  · have same := BFEquiv.zero.mp (hs.mono bot_le)
    have := same.holds (.eq (Fin.natAdd n (f i)) (Fin.castAdd m i))
    simpa using this.mp (by simpa using congrFun eq i)

theorem extend_at_limit {m n : ℕ} {a b : Fin n → M}
    (h : BFEquiv (L := chartLanguage) (ξ + ω) n a b)
    (xs : Fin m → M) (f : Fin n → Fin m) (eq : xs ∘ f = a) :
    ∃ ys, BFEquiv (L := chartLanguage) ξ m xs ys ∧ ys ∘ f = b :=
  extend_cover (h.mono (add_le_add_right (natCast_lt_omega0 m).le ξ)) xs f eq

theorem Determines.larger {U V : Set M} (h : Determines l U ξ) (sub : U ⊆ V) : Determines l V ξ := by
  intro n D xs o incl
  exact (h _ D xs o (sub.trans incl)).mono fun _ i => mem_indices.mpr (sub (mem_indices.mp i))

/-- A further finite cover detects any failure of the determining property. -/
theorem Determines.transfer {n} {a b : Fin n → M} (u : Receiver ξ l)
    (h : Determines l (range a) ξ) (bf : BFEquiv (L := chartLanguage) (ξ + ω) n a b) :
    Determines l (range b) ξ := by
  intro m D ys occ sub
  choose f hf using fun i => sub (mem_range_self i)
  obtain ⟨xs,matchD,eq⟩ := extend_at_limit bf.symm ys f (funext hf)
  have other := (depth_iff u u occ).mp matchD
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
        exact_above_determining rec ((det.larger sub).transfer rec h)) (finite_range _)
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

/-- Any offset can be requested on a point of singleton grade one. -/
theorem Receiver.unit_offset {η} (rec : Receiver η l) (lt : ξ < η) (d : ℕ+) :
    ∃ x : M, Names (Generic.uniform ξ 1).base (fun _ => x) ∧ l x = some (ξ,d) := by
  let D : Chart (Fin 1) η := {
    tables := Uniform.tables _ 1
    legal := Uniform.legal _
    label := fun _ => some (ξ,d)
    visible := fun _ => by simp [Stamp.project,lt]
    blocks := by
      intro β _
      apply Uniform.lawful_of_cap
      refine .inr (fun i hi => ?_)
      rw [Uniform.grade 1 ⟨i,hi⟩]
      apply min_eq_right
      by_cases hb : ξ = β
      · simp [Stamp.offset,hb, show 1 ≤ d.val from d.pos]
      · simp [Stamp.offset,hb] }
  let e := Generic.empty_embeds D (Chart.emptyMap 1)
  have fixed := (Chart.fixed_empty_iff D (Chart.emptyMap 1)).mpr
    (D.tables.grade_eq_zero_iff.mpr (by ext; simp [D,finalTop]))
  have root : Occurs l (Generic.uniform η 0) Fin.elim0 :=
    ⟨names_empty rec.1,fun i => Fin.elim0 i⟩
  obtain ⟨ys,o,_⟩ := rec.copy e fixed root
  have eq : (fun _ : Fin 1 => ys 0) = ys := funext fun i => congrArg ys (Subsingleton.elim _ i)
  exact ⟨ys 0,eq.symm ▸ o.1,o.2 0⟩

theorem successor_unstable (h : Reaches M (Order.succ ξ)) :
    ¬ SelfStabilizesCompletely (L := chartLanguage) M ξ := by
  obtain ⟨k,rec⟩ := h
  intro stable
  obtain ⟨x,hx,sx⟩ := rec.unit_offset (Order.lt_succ ξ) 1
  obtain ⟨y,hy,sy⟩ := rec.unit_offset (Order.lt_succ ξ) 2
  have u := receiver_project rec (Order.le_succ ξ)
  have matchXY : Match (fun x => (k x).project ξ) (fun x => (k x).project ξ)
      (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) :=
    ⟨_,_,_,_,id,hx,hy,fun _ => by simp [sx,sy,Stamp.project],rfl,rfl⟩
  have eq := stamps_of_depth _ rec rec
    (stable.bfEquiv_of_bfEquiv (β := Order.succ ξ) (matchXY.depth ξ u u)) 0
  simp [sx,sy] at eq

/-- Stabilization has not occurred below the first uncountable ordinal
precisely when the receiving tower reaches that ordinal. -/
theorem reaches_iff_unstable (base : Reaches M 0) :
    Reaches M ω₁ ↔ ∀ ξ < (ω₁ : Ordinal.{0}), ¬ SelfStabilizesCompletely (L := chartLanguage) M ξ := by
  constructor
  · exact fun h _ lt => successor_unstable (h.below (Order.succ_le_of_lt lt))
  intro never
  suffices go : ∀ ξ ≤ ω₁, Reaches M ξ from go _ le_rfl
  intro α
  induction α using Ordinal.limitRecOn with
  | zero => exact fun _ => base
  | add_one α ih =>
    intro le
    have lt := Order.succ_le_iff.mp le
    obtain ⟨l,rec⟩ := ih lt.le
    by_contra miss
    exact never _ (isPrincipal_add_omega 1 (isPrincipal_add_omega 1 lt omega0_lt_omega_one)
      omega0_lt_omega_one) (terminal_stable rec miss)
  | limit α hl ih =>
    intro le
    exact Reaches.limit hl (fun β lt => ih β lt (lt.le.trans le))

end VCSimpler.Reading
