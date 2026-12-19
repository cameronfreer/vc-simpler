module

public import VCSimpler.GeneratedDepth

/-! # A finite back-and-forth game with a local swap

The two moving tuples are matched in both directions. Other points are
matched to themselves. A move can enlarge both moving tuples, so their
mutual separation needs twice the allowance for a fixed point.

The base distance is two, independently of arity. Every named chart is
connected by pairs at distance at most two, by binary splitting.
-/

@[expose] public section

namespace VCSimpler.Reading

open TauCeti Ordinal Coding Chart Context

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

namespace LocalSwap

/-- Propagation of a property along pairs at distance at most two. -/
private def Connected (d : M → M → ℕ) {n : ℕ} (u : Fin n → M) : Prop :=
  ∀ P : Fin n → Prop, (∀ i j, d (u j) (u i) ≤ 2 → P i → P j) → ∀ i j, P i → P j

private theorem named_connected (law : Lawful ξ l) (d : M → M → ℕ)
    (atom : ∀ {m} {C : BaseChart m} {xs : Fin m → M}, Names C xs →
      ∀ i j, d (xs i) (xs j) ≤ m)
    {m} {C : BaseChart m} {xs : Fin m → M} (hn : Names C xs) : Connected d xs := by
  intro P step
  suffices go : ∀ U, C.val.closed U → ∀ i ∈ U, ∀ j ∈ U, P i → P j from
    fun i j => go _ C.val.univ_closed i (Finset.mem_univ _) j (Finset.mem_univ _)
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hu i hi j hj
    by_cases small : U.card ≤ 2
    · let D := law.namedChart C xs hn
      let t := U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
      have cl : D.tables.closed (carrier t) := by
        rw [show carrier t = U by
          unfold carrier t
          rw [← Finset.map_map]
          simp [Finset.attach_map_val]]
        exact hu
      have name : Names (D.restrict t cl).base (xs ∘ t) :=
        ((diagram_of_names law hn).2 _ _ t).mpr (D.restrict_embeds t cl).fits
      apply step i j
      have h := (atom name (U.equivFin ⟨j, hj⟩) (U.equivFin ⟨i, hi⟩)).trans small
      simpa [t] using h
    obtain ⟨A, B, au, bu, ha, hb, _, ca, cb, cover⟩ : Splits C.val.closed U :=
      C.val.binary hu (by omega)
    have left := ih A ⟨au, fun h =>
      Nat.not_succ_le_self _ (ca.trans_le (Finset.card_le_card h))⟩ ha
    have right := ih B ⟨bu, fun h =>
      Nat.not_succ_le_self _ (cb.trans_le (Finset.card_le_card h))⟩ hb
    have meet : 0 < (A ∩ B).card := by
      have count := Finset.card_union_add_card_inter A B
      have bound := Finset.card_le_card (Finset.union_subset au bu)
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp meet
    obtain ⟨za, zb⟩ := Finset.mem_inter.mp hz
    have side (k) (hk : k ∈ U) : k ∈ A ∨ k ∈ B := by
      have proper : {k} ⊂ U := by
        refine ⟨Finset.singleton_subset_iff.mpr hk, fun h => ?_⟩
        have := Finset.card_le_card h
        rw [Finset.card_singleton] at this
        omega
      simpa only [Finset.singleton_subset_iff] using cover _ (C.val.singleton_closed k) proper
    have middle : P i → P z := (side i hi).elim (fun h => left i h z za)
      (fun h => right i h z zb)
    exact fun pi => (side j hj).elim (fun h => left z za j h (middle pi))
      (fun h => right z zb j h (middle pi))

private def radius (j : ℕ) := 2 * 2 ^ j

private theorem radius_succ (j : ℕ) : radius (j+1) = 2 * radius j := by
  unfold radius
  rw [pow_succ']

/-- The two orientations of the swap, and the points played by identity. -/
private def Part (d : M → M → ℕ) (r : ℕ) {m : ℕ} (a b : Fin m → M) (x y : M) : Prop :=
  (∃ i, x = a i ∧ y = b i) ∨ (∃ i, x = b i ∧ y = a i) ∨
    x = y ∧ ∀ i, r < d x (a i) ∧ r < d x (b i)

/-- At depth `j` the two moving tuples must be more than `2 * radius j - 2`
apart. Fixed points need only be more than `radius j` away from each tuple.
Both bounds start at two when `j = 0`. -/
private def Position (d : M → M → ℕ) (j : ℕ) {n} (u v : Fin n → M) : Prop :=
  ∃ m, ∃ a b : Fin m → M,
    BFEquiv (L := chartLanguage) (ω + (j : Ordinal.{0})) m a b ∧
    (∀ i h, 2 * radius j < d (a i) (b h) + 2) ∧
    ∀ i, Part d (radius j) a b (u i) (v i)

variable {d : M → M → ℕ} {m n j r : ℕ} {a b : Fin m → M} {u v : Fin n → M} {x y : M}

omit [chartLanguage.Structure M] in
private theorem Part.rev (h : Part d r a b x y) : Part d r b a x y := by
  rcases h with h | h | ⟨e, h⟩
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr ⟨e, fun i => (h i).symm⟩)

private theorem Position.symm (h : Position d j u v) : Position d j v u := by
  obtain ⟨m, a, b, bf, far, parts⟩ := h
  refine ⟨m, a, b, bf, far, fun i => ?_⟩
  rcases parts i with ⟨s, p, q⟩ | ⟨s, p, q⟩ | ⟨e, h⟩
  · exact .inr (.inl ⟨s, q, p⟩)
  · exact .inl ⟨s, q, p⟩
  · exact .inr (.inr ⟨e.symm, e ▸ h⟩)

omit [chartLanguage.Structure M] in
/-- If a connected list meets one moving tuple, the whole list follows
that orientation of the match. -/
private theorem one_side (conn : Connected d u) (far : ∀ i h, 2 < d (b h) (a i))
    (parts : ∀ i, Part d 2 a b (u i) (v i))
    (hit : ∃ i t, u i = a t ∧ v i = b t) :
    ∃ f : Fin n → Fin m, u = a ∘ f ∧ v = b ∘ f := by
  let P (i : Fin n) := ∃ t, u i = a t ∧ v i = b t
  have step (i k) (near : d (u k) (u i) ≤ 2) (hi : P i) : P k := by
    obtain ⟨t, ht, _⟩ := hi
    rw [ht] at near
    rcases parts k with h | ⟨s, hs, _⟩ | ⟨_, h⟩
    · exact h
    · rw [hs] at near
      exact ((far t s).not_ge near).elim
    · exact ((h t).1.not_ge near).elim
  obtain ⟨i, hi⟩ := hit
  choose f hf hg using fun k => conn P step i k hi
  exact ⟨f, funext hf, funext hg⟩

private theorem Position.block (sym : ∀ x y, d x y = d y x)
    (h : Position d 0 u v) {q : ℕ} (f : Fin q → Fin n) (conn : Connected d (u ∘ f)) :
    BFEquiv (L := chartLanguage) (ω : Ordinal.{0}) q (u ∘ f) (v ∘ f) := by
  obtain ⟨m, a, b, bf, far, parts⟩ := h
  have match' : BFEquiv (L := chartLanguage) (ω : Ordinal.{0}) m a b := by simpa using bf
  have dist (i t) : 2 < d (a i) (b t) := by
    have := far i t
    change 2 * 2 < _ at this
    omega
  by_cases left : ∃ i t, (u ∘ f) i = a t ∧ (v ∘ f) i = b t
  · obtain ⟨g, hu, hv⟩ := one_side (v := v ∘ f) conn (fun i t => (dist i t).trans_eq (sym _ _))
      (fun i => parts (f i)) left
    rw [hu, hv]
    exact match'.comp g
  by_cases right : ∃ i t, (u ∘ f) i = b t ∧ (v ∘ f) i = a t
  · obtain ⟨g, hu, hv⟩ := one_side (v := v ∘ f) conn (fun i t => dist t i)
      (fun i => (parts (f i)).rev) right
    rw [hu, hv]
    exact match'.symm.comp g
  have eq : u ∘ f = v ∘ f := by
    funext i
    rcases parts (f i) with h | h | h
    · exact (left ⟨i, h⟩).elim
    · exact (right ⟨i, h⟩).elim
    · exact h.1
  rw [eq]

private theorem Position.zero (law : Lawful ξ l)
    (sym : ∀ x y, d x y = d y x) (diag : ∀ x, d x x = 0)
    (id0 : ∀ x y, d x y = 0 → x = y)
    (atom : ∀ {m} {C : BaseChart m} {xs : Fin m → M}, Names C xs →
      ∀ i j, d (xs i) (xs j) ≤ m)
    (pres : ∀ {m} {a b : Fin m → M},
      BFEquiv (L := chartLanguage) (ω : Ordinal.{0}) m a b →
      ∀ i j, d (a i) (a j) = d (b i) (b j))
    (h : Position d 0 u v) : SameAtomicType (L := chartLanguage) u v := by
  have eq {s t : Fin n → M} (pos : Position d 0 s t) (i j : Fin n) (e : s i = s j) :
      t i = t j := by
    have c : Connected d (s ∘ ![i,j]) := by
      have all : ∀ k, (s ∘ ![i,j]) k = s j := Fin.forall_fin_two.mpr ⟨e, rfl⟩
      intro P step p q
      apply step p q
      rw [all, all, diag]
      exact Nat.zero_le _
    have same : d (s i) (s j) = d (t i) (t j) := pres (pos.block sym _ c) 0 1
    apply id0
    rw [← same, e, diag]
  have rel {s t : Fin n → M} (pos : Position d 0 s t) {q} (C : BaseChart q)
      (f : Fin q → Fin n) (hn : Names C (s ∘ f)) : Names C (t ∘ f) := by
    have same := pos.block sym f (named_connected law d atom hn)
    exact (same.sameAtomicType.rel_iff C id).mp hn
  exact (sameAtomicType_iff ..).mpr
    ⟨fun i j => ⟨eq h i j, eq h.symm i j⟩, fun C f => ⟨rel h C f, rel h.symm C f⟩⟩

/-- Both moving tuples can grow by one radius. The triangle inequality
spends two radii between them, and just one against each fixed point. -/
private theorem grow (sym : ∀ x y, d x y = d y x)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (far : ∀ i h, 2 * (2 * radius j) < d (a i) (b h) + 2)
    (parts : ∀ i, Part d (2 * radius j) a b (u i) (v i))
    {p} {a' b' : Fin p → M}
    (bf : BFEquiv (L := chartLanguage) (ω + (j : Ordinal.{0})) p a' b')
    (keep : ∀ i, ∃ t, a i = a' t ∧ b i = b' t)
    (near : ∀ t, ∃ i, d (a' t) (a i) ≤ radius j ∧ d (b' t) (b i) ≤ radius j)
    (new : Part d (radius j) a' b' x y) :
    Position d j (Fin.snoc u x) (Fin.snoc v y) := by
  refine ⟨p, a', b', bf, ?_, ?_⟩
  · intro s t
    obtain ⟨i, hi, _⟩ := near s
    obtain ⟨h, _, hh⟩ := near t
    have sep := far i h
    have first := tri (a i) (a' s) (b h)
    have second := tri (a' s) (b' t) (b h)
    rw [sym (a i) (a' s)] at first
    omega
  · intro k
    induction k using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using new
    | cast k =>
      simp only [Fin.snoc_castSucc]
      rcases parts k with ⟨i, hi, gi⟩ | ⟨i, hi, gi⟩ | ⟨e, h⟩
      · obtain ⟨t, ht, gt⟩ := keep i
        exact .inl ⟨t, hi.trans ht, gi.trans gt⟩
      · obtain ⟨t, ht, gt⟩ := keep i
        exact .inr (.inl ⟨t, hi.trans gt, gi.trans ht⟩)
      · refine .inr (.inr ⟨e, fun t => ?_⟩)
        obtain ⟨i, ha, hb⟩ := near t
        obtain ⟨da, db⟩ := h i
        have ta := tri (u k) (a' t) (a i)
        have tb := tri (u k) (b' t) (b i)
        omega

private theorem Position.forth
    (sym : ∀ x y, d x y = d y x) (diag : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (pres : ∀ {m} {a b : Fin m → M},
      BFEquiv (L := chartLanguage) (ω : Ordinal.{0}) m a b →
      ∀ i j, d (a i) (a j) = d (b i) (b j))
    (h : Position d (j+1) u v) (x : M) :
    ∃ y, Position d j (Fin.snoc u x) (Fin.snoc v y) := by
  obtain ⟨m, a, b, bf, far, parts⟩ := h
  rw [radius_succ] at far parts
  rw [Nat.cast_succ, ← add_assoc] at bf
  have close (a b : Fin m → M)
      (e : BFEquiv (L := chartLanguage) (ω + (j : Ordinal.{0}) + 1) m a b)
      (sep : ∀ i t, 2 * (2 * radius j) < d (a i) (b t) + 2)
      (old : ∀ i, Part d (2 * radius j) a b (u i) (v i))
      (hit : ∃ i, d x (a i) ≤ radius j) :
      ∃ y, Position d j (Fin.snoc u x) (Fin.snoc v y) := by
    obtain ⟨i, hi⟩ := hit
    obtain ⟨y, hy⟩ := ((BFEquiv.add_one _ _ _).mp e).2.1 x
    have eq := pres (hy.mono le_self_add) (Fin.last m) i.castSucc
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at eq
    refine ⟨y, grow sym tri sep old hy (fun t => ⟨t.castSucc, by simp⟩) ?_
      (.inl ⟨Fin.last m, by simp⟩)⟩
    intro t
    induction t using Fin.lastCases with
    | last => exact ⟨i, by simpa only [Fin.snoc_last, ← eq] using And.intro hi hi⟩
    | cast t => exact ⟨t, by simp [diag]⟩
  by_cases ha : ∃ i, d x (a i) ≤ radius j
  · exact close a b bf far parts ha
  by_cases hb : ∃ i, d x (b i) ≤ radius j
  · exact close b a bf.symm (fun i t => by rw [sym (b i)]; exact far t i)
      (fun i => (parts i).rev) hb
  push Not at ha hb
  have prev := ((BFEquiv.add_one _ _ _).mp bf).1
  exact ⟨x, grow sym tri far parts prev (fun i => ⟨i, rfl, rfl⟩)
    (fun i => ⟨i, by simp [diag]⟩) (.inr (.inr ⟨rfl, fun i => ⟨ha i, hb i⟩⟩))⟩

private theorem Position.game (law : Lawful ξ l)
    (sym : ∀ x y, d x y = d y x) (diag : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) (id0 : ∀ x y, d x y = 0 → x = y)
    (atom : ∀ {m} {C : BaseChart m} {xs : Fin m → M}, Names C xs →
      ∀ i j, d (xs i) (xs j) ≤ m)
    (pres : ∀ {m} {a b : Fin m → M},
      BFEquiv (L := chartLanguage) (ω : Ordinal.{0}) m a b →
      ∀ i j, d (a i) (a j) = d (b i) (b j))
    (h : Position d j u v) : BFEquiv (L := chartLanguage) (j : Ordinal.{0}) n u v := by
  induction j generalizing n with
  | zero =>
    rw [Nat.cast_zero, BFEquiv.zero]
    exact h.zero law sym diag id0 atom pres
  | succ j ih =>
    have play {s t : Fin n → M} (pos : Position d (j+1) s t) (x : M) :
        ∃ y, BFEquiv (L := chartLanguage) (j : Ordinal.{0}) (n+1)
          (Fin.snoc s x) (Fin.snoc t y) :=
      (pos.forth sym diag tri pres x).imp fun _ e => ih e
    rw [Nat.cast_succ, BFEquiv.add_one]
    refine ⟨?_, play h, fun y => (play h.symm y).imp fun _ e => e.symm⟩
    -- Restrict any one-point extension to recover the preceding level.
    have := law.infinite
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    obtain ⟨y, e⟩ := play h x
    simpa only [Function.comp_def, Fin.snoc_castSucc] using e.comp Fin.castSucc

private theorem budget (k : ℕ) : 2 * radius k ≤ (k+2) * 2^k + 2 := by
  match k with
  | 0 | 1 => decide
  | k+2 =>
    unfold radius
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (show 2 * 2 ≤ k+2+2 by omega)).trans (Nat.le_add_right ..)

end LocalSwap

open LocalSwap in
/-- At finite depth, two sufficiently separated points matching at depth
`ω + k` can be interchanged while holding a distant parameter fixed. -/
theorem local_swap (law : Lawful ξ l) (d : M → M → ℕ)
    (sym : ∀ x y, d x y = d y x) (diag : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) (id0 : ∀ x y, d x y = 0 → x = y)
    (atom : ∀ {m} {C : BaseChart m} {xs : Fin m → M}, Names C xs →
      ∀ i j, d (xs i) (xs j) ≤ m)
    (pres : ∀ {m} {a b : Fin m → M},
      BFEquiv (L := chartLanguage) (ω : Ordinal.{0}) m a b →
      ∀ i j, d (a i) (a j) = d (b i) (b j))
    (k : ℕ) {x y z : M}
    (same : BFEquiv (L := chartLanguage) (ω + (k : Ordinal.{0})) 1 (fun _ => x) (fun _ => y))
    (xy : (k+2)*2^k < d x y) (xz : (k+2)*2^k < d x z) (yz : (k+2)*2^k < d y z) :
    BFEquiv (L := chartLanguage) (k : Ordinal.{0}) 2 ![x,z] ![y,z] := by
  have le : radius k ≤ (k+2)*2^k := Nat.mul_le_mul_right _ (by omega)
  refine Position.game law sym diag tri id0 atom pres ⟨1, _, _, same, ?_, ?_⟩
  · intro i t
    exact (budget k).trans_lt (Nat.add_lt_add_right xy 2)
  · refine Fin.forall_fin_two.mpr ⟨.inl ⟨0, rfl, rfl⟩, .inr (.inr ⟨rfl, fun i => ?_⟩)⟩
    change radius k < d z x ∧ radius k < d z y
    rw [sym z x, sym z y]
    exact ⟨le.trans_lt xz, le.trans_lt yz⟩

end VCSimpler.Reading
