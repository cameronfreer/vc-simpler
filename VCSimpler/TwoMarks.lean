module

public import VCSimpler.Rejection

/-! # Two successive exceptional lists already force an order pattern

One alternative uses a single test and varies the first mark. In the
other, the left coordinates are individual demands in one missing list.
-/

@[expose] public section

namespace VCSimpler.Cuts

open Set ListDescent

variable {L : Type*}

/-- Order demands by implication in the approximating lists. Packing
two demands into one makes this preorder directed. -/
theorem approximation_matrix {G : Set (Set L)} {r : Set L} (h : Approximated G r)
    (pack : ∀ d ∈ r, ∀ e ∈ r, ∃ f ∈ r, ∀ s ∈ G, f ∈ s → d ∈ s ∧ e ∈ s)
    (v : ℕ → r) :
    ∃ (t : ℕ → Set L) (a : ℕ → L), (∀ i, t i ∈ G ∧ t i ⊂ r) ∧
      (∀ i, a i ∈ r) ∧ (∀ i j, a j ∈ t i ↔ j ≤ i) ∧
      (∀ i j, j ≤ i → (v j).val ∈ t i) := by
  let o : Preorder r := {
    le := fun a b => ∀ s ∈ G, b.val ∈ s → a.val ∈ s
    le_refl := fun _ _ _ p => p
    le_trans := fun _ _ _ h k s u p => h s u (k s u p) }
  have up (d e : r) : ∃ f, d ≤ f ∧ e ≤ f := by
    obtain ⟨f,hf,b⟩ := pack _ d.property _ e.property
    exact ⟨⟨f,hf⟩,fun s g w => (b s g w).1,fun s g w => (b s g w).2⟩
  let T := {s : Set L // s ∈ G ∧ s ⊂ r}
  let hit (s : T) (d : r) := d.val ∈ s.val
  have many (d : r) : ∃ s e, d ≤ e ∧ hit s e := by
    obtain ⟨s,g,l,u⟩ := h {d.val} (finite_singleton _) (singleton_subset_iff.mpr d.property)
    exact ⟨⟨s,g,l⟩,d,le_rfl,u (mem_singleton _)⟩
  have stop (s : T) : ∃ d, ∀ e, d ≤ e → ¬hit s e := by
    obtain ⟨d,p,k⟩ := exists_of_ssubset s.property.2
    exact ⟨⟨d,p⟩,fun _ le h => k (le s.val s.property.1 h)⟩
  obtain ⟨t,a,_,vle,_,pat⟩ := raw_half_graph up hit many stop v
  have same (i j : ℕ) : (a j).val ∈ (t i).val ↔ j ≤ i := by
    rw [← pat i j]
    exact ⟨fun p => ⟨a j,le_rfl,p⟩,fun ⟨_,le,p⟩ => le _ (t i).property.1 p⟩
  exact ⟨fun i => (t i).val,fun i => (a i).val,fun i => (t i).property,
    fun i => (a i).property,same,fun i j le => vle j _ (t i).property.1 ((same i j).mpr le)⟩

/-- Imitation is used only to obtain a candidate with an extra demand
and the same first-mark tests as a genuine second mark. -/
theorem two_marks {C X D : Type*} [Preorder C]
    (up : ∀ x y : C, ∃ z, x ≤ z ∧ y ≤ z)
    (test : C → X → Set D) (rows : X → Set (Set L)) (goal : Set (Set L))
    (pack : ∀ c a : C, c ≤ a → ∀ x, ∀ d ∈ test c x, ∃ e ∈ test a x,
      ∀ b y, e ∈ test b y → ∃ u, d ∈ test u y)
    (bound : ∀ x, ∀ r ∈ rows x, ∀ F : Set L, F.Finite → F ⊆ r →
      ∃ c, ∃ d ∈ test c x, ∀ b y, d ∈ test b y → ∃ s ∈ rows y, F ⊆ s ∧ s ⊆ r)
    (imit : ∀ c, ∃ x y, rows y = goal ∧ test c x = test c y ∧ ∃ r ∈ rows x, r ∉ goal)
    (v : ℕ → C) :
    (∃ x, ∃ r ∈ rows x, r ∉ goal ∧ Approximated goal r) ∨
    (∃ (c : ℕ → C) (y : ℕ → X), StrictMono c ∧ (∀ i, v i ≤ c i) ∧
      (∀ i, rows (y i) ≠ goal) ∧
      (∀ i j, rejects test (fun z => rows z = goal) (c i) (y j) ↔ j < i)) := by
  by_cases h : ∃ x, ∃ r ∈ rows x, r ∉ goal ∧ Approximated goal r
  · exact .inl h
  right
  let q (z : X) := rows z = goal
  let w (r : Set L) (x : X) := r ∈ rows x ∧ r ∉ goal
  have stop (r : Set L) (x : X) (e : w r x) : ∃ c, rejects test q c x := by
    exact (reject_or_approx test q rows goal (fun _ u => u) e.2 (bound x r e.1)).resolve_right
      (fun a => h ⟨x,r,e.1,e.2,a⟩)
  have esc (c : C) : ∃ r x, w r x ∧ ¬rejects test q c x := by
    obtain ⟨x,y,p,e,r,u,k⟩ := imit c
    refine ⟨r,x,⟨u,k⟩,?_⟩
    rintro ⟨d,hd,fail⟩
    exact fail c y (e ▸ hd) p
  obtain ⟨c,y,cm,cv,g,m⟩ := rejection_matrix up (rejects test q) (fun _ _ le _ => reject_mono test q pack le) w stop esc v
  refine ⟨c,y,cm,cv,?_,m⟩
  intro i
  obtain ⟨r,e,n⟩ := g i
  exact fun eq => n (eq ▸ e)

end VCSimpler.Cuts
