module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.Sum.Basic

/-! Three-colour witnesses for signed tests, indexed from zero. -/

@[expose] public section

namespace VCSimpler.FO.Colour

inductive Hue where
  | blank | red | gray
  deriving DecidableEq, Repr

open Hue

variable {k m : ℕ} {α β : Type*}

/-- Adjacency on the cycle of length k - 3, before imposing the vertex bounds. -/
def Along (k i j : ℕ) : Prop :=
  i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 4 = k) ∨ (j = 0 ∧ i + 4 = k)

/-- The three pendant vertices in order, with their cycle attachments. -/
def Pendant (k i j : ℕ) : Prop :=
  (i = 0 ∧ j + 3 = k) ∨ (i = 1 ∧ j + 2 = k) ∨ (i = 3 ∧ j + 1 = k)

def Adj (k i j : ℕ) : Prop :=
  (i + 3 < k ∧ j + 3 < k ∧ Along k i j) ∨ Pendant k i j ∨ Pendant k j i

instance (k i j : ℕ) : Decidable (Adj k i j) := by
  unfold Adj Along Pendant
  infer_instance

/-- A red cycle on the first k - 3 vertices, with red leaves at 0, 1, 3.
All remaining distinct pairs are gray. -/
def pattern (k : ℕ) (i j : Fin k) : Hue :=
  if i = j then blank else if Adj k i j then red else gray

theorem pattern_symm (i j : Fin k) : pattern k i j = pattern k j i := by
  have e : Adj k i j ↔ Adj k j i := by unfold Adj Along; tauto
  simp only [pattern, eq_comm (a := i) (b := j), e]

@[simp] theorem pattern_blank_iff (i j : Fin k) : pattern k i j = blank ↔ i = j := by
  unfold pattern
  split_ifs <;> simp_all

theorem pattern_red_iff (i j : Fin k) (ne : i ≠ j) :
    pattern k i j = red ↔ Adj k i j := by
  simp [pattern, ne]

/-- Only distinct pairs are tested, so the ambient diagonal is immaterial. -/
def Copy (C : α → α → Hue) (f : Fin k → α) : Prop :=
  Function.Injective f ∧ ∀ i j, i ≠ j → C (f i) (f j) = pattern k i j

private theorem map_adj {f : Fin k → Fin m} (hf : Copy (pattern m) f)
    (i j : Fin k) (ne : i ≠ j) (e : Adj k i j) : Adj m (f i) (f j) :=
  (pattern_red_iff _ _ (hf.1.ne ne)).mp ((hf.2 _ _ ne).trans ((pattern_red_iff _ _ ne).mpr e))

private theorem cycle_neighbors (hk : 9 ≤ k) (i : Fin k) (hi : i.val + 3 < k) :
    ∃ a b : Fin k, a.val + 3 < k ∧ b.val + 3 < k ∧ a ≠ b ∧ i ≠ a ∧ i ≠ b ∧
      Adj k i a ∧ Adj k i b := by
  have aux (x y : ℕ) (hx : x + 3 < k) (hy : y + 3 < k)
      (ne : x ≠ y) (ix : i.val ≠ x) (iy : i.val ≠ y)
      (ex : Along k i x) (ey : Along k i y) :
      ∃ a b : Fin k, a.val + 3 < k ∧ b.val + 3 < k ∧ a ≠ b ∧ i ≠ a ∧ i ≠ b ∧
        Adj k i a ∧ Adj k i b :=
    ⟨⟨x, by omega⟩, ⟨y, by omega⟩, hx, hy,
      fun e => ne (congrArg Fin.val e), fun e => ix (congrArg Fin.val e),
      fun e => iy (congrArg Fin.val e),
      .inl ⟨hi, hx, ex⟩, .inl ⟨hi, hy, ey⟩⟩
  by_cases z : i.val = 0
  · apply aux (k - 4) 1 <;> (try unfold Along) <;> omega
  by_cases last : i.val + 4 = k
  · apply aux (i.val - 1) 0 <;> (try unfold Along) <;> omega
  apply aux (i.val - 1) (i.val + 1) <;> (try unfold Along) <;> omega

private theorem two_neighbors {i a b : ℕ} (hm : 9 ≤ m)
    (ha : Adj m i a) (hb : Adj m i b) (ne : a ≠ b) : i + 3 < m := by
  unfold Adj Pendant at *
  omega

private theorem three_neighbors {i a b c : ℕ} (hm : 9 ≤ m)
    (ha : Adj m i a) (hb : Adj m i b) (hc : Adj m i c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : i = 0 ∨ i = 1 ∨ i = 3 := by
  have hi := two_neighbors hm ha hb ab
  by_contra unmarked
  have bound (x : ℕ) (h : Adj m i x) : Along m i x := by
    unfold Adj Pendant at h
    rcases h with h | h | h
    · exact h.2.2
    · omega
    · omega
  have ea := bound a ha
  have eb := bound b hb
  have ec := bound c hc
  have small (x : ℕ) (h : Adj m i x) : x + 3 < m := by
    unfold Adj Pendant at h
    omega
  have sa := small a ha
  have sb := small b hb
  have sc := small c hc
  clear ha hb hc bound small
  unfold Along at *
  omega

private theorem cycle_map (hk : 9 ≤ k) (hm : 9 ≤ m) {f : Fin k → Fin m}
    (hf : Copy (pattern m) f) (i : Fin k) (hi : i.val + 3 < k) :
    (f i).val + 3 < m := by
  obtain ⟨a, b, _, _, ab, ia, ib, ea, eb⟩ := cycle_neighbors hk i hi
  exact two_neighbors hm (map_adj hf i a ia ea) (map_adj hf i b ib eb)
    (fun e => hf.1.ne ab (Fin.ext e))

private theorem marked_map (hk : 9 ≤ k) (hm : 9 ≤ m) {f : Fin k → Fin m}
    (hf : Copy (pattern m) f) (i c : Fin k) (leaf : Pendant k i c) :
    (f i).val = 0 ∨ (f i).val = 1 ∨ (f i).val = 3 := by
  have hi : i.val + 3 < k := by unfold Pendant at leaf; omega
  have hc : k ≤ c.val + 3 := by unfold Pendant at leaf; omega
  obtain ⟨a, b, ha, hb, ab, ia, ib, ea, eb⟩ := cycle_neighbors hk i hi
  have ne {x y : Fin k} (h : x ≠ y) : (f x).val ≠ (f y).val :=
    fun e => hf.1.ne h (Fin.ext e)
  exact three_neighbors hm (map_adj hf i a ia ea) (map_adj hf i b ib eb)
    (map_adj hf i c (by omega) (.inr (.inl leaf))) (ne ab) (ne (by omega)) (ne (by omega))

private theorem along_map (hk : 9 ≤ k) (hm : 9 ≤ m) {f : Fin k → Fin m}
    (hf : Copy (pattern m) f) (i j : Fin k) (hi : i.val + 3 < k) (hj : j.val + 3 < k)
    (e : Along k i j) : Along m (f i) (f j) := by
  have ne : i ≠ j := by unfold Along at e; omega
  have a := cycle_map hk hm hf i hi
  have b := cycle_map hk hm hf j hj
  rcases map_adj hf i j ne (.inl ⟨hi, hj, e⟩) with h | h | h
  · exact h.2.2
  · unfold Pendant at h; omega
  · unfold Pendant at h; omega

private theorem orient {z u v w : ℕ} (hm : 9 ≤ m)
    (hz : z = 0 ∨ z = 1 ∨ z = 3) (hu : u = 0 ∨ u = 1 ∨ u = 3)
    (hw : w = 0 ∨ w = 1 ∨ w = 3) (zw : z ≠ w) (uw : u ≠ w)
    (zu : Along m z u) (uv : Along m u v) (vw : Along m v w) :
    z = 0 ∧ u = 1 := by
  unfold Along at *
  omega

/-- The adjacent marked pair and the marked pair at distance two orient
the cycle. Its closing edge determines the length, then the leaves are forced. -/
theorem rigid (hk : 9 ≤ k) (hm : 9 ≤ m) {f : Fin k → Fin m}
    (hf : Copy (pattern m) f) : k = m ∧ ∀ i, (f i).val = i.val := by
  let z : Fin k := ⟨0, by omega⟩
  let u : Fin k := ⟨1, by omega⟩
  let v : Fin k := ⟨2, by omega⟩
  let w : Fin k := ⟨3, by omega⟩
  have edge (i j : Fin k) (hi : i.val + 3 < k) (hj : j.val + 3 < k)
      (e : Along k i j) := along_map hk hm hf i j hi hj e
  have ne {x y : Fin k} (h : x ≠ y) : (f x).val ≠ (f y).val :=
    fun e => hf.1.ne h (Fin.ext e)
  obtain ⟨hz, hu⟩ := orient hm
    (marked_map hk hm hf z ⟨k - 3, by omega⟩ (.inl ⟨rfl, Nat.sub_add_cancel (by omega)⟩))
    (marked_map hk hm hf u ⟨k - 2, by omega⟩ (.inr (.inl ⟨rfl, Nat.sub_add_cancel (by omega)⟩)))
    (marked_map hk hm hf w ⟨k - 1, by omega⟩ (.inr (.inr ⟨rfl, Nat.sub_add_cancel (by omega)⟩)))
    (ne (by simp [z, w])) (ne (by simp [u, w]))
    (edge z u (by simp [z]; omega) (by simp [u]; omega) (.inl rfl))
    (edge u v (by simp [u]; omega) (by simp [v]; omega) (.inl rfl))
    (edge v w (by simp [v]; omega) (by simp [w]; omega) (.inl rfl))
  have fixed (i : Fin k) (hi : i.val + 3 < k) : (f i).val = i.val := by
    obtain ⟨i, hi'⟩ := i
    change i + 3 < k at hi
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      match i with
      | 0 => exact hz
      | 1 => exact hu
      | n + 2 =>
        let a : Fin k := ⟨n, by omega⟩
        let b : Fin k := ⟨n + 1, by omega⟩
        let c : Fin k := ⟨n + 2, hi'⟩
        have ha : (f a).val = n := ih n (by omega) a.isLt (by omega)
        have hb : (f b).val = n + 1 := ih (n + 1) (by omega) b.isLt (by omega)
        have e := edge b c (by simp only [b]; omega) hi (.inl rfl)
        have hca : f c ≠ f a := hf.1.ne (by simp [c, a])
        have hcz : f c ≠ f z := hf.1.ne (by simp [c, z])
        change (f c).val = n + 2
        unfold Along at e
        omega
  let t : Fin k := ⟨k - 4, by omega⟩
  have ht : (f t).val = k - 4 := fixed t (by simp only [t]; omega)
  have close := edge z t (by simp only [z]; omega) (by simp only [t]; omega)
    (.inr (.inr (.inl ⟨rfl, Nat.sub_add_cancel (by omega)⟩)))
  have eq : k = m := by unfold Along at close; omega
  refine ⟨eq, fun i => ?_⟩
  by_cases h : i.val + 3 < k
  · exact fixed i h
  have out : m ≤ (f i).val + 3 := by
    by_contra bad
    let a : Fin k := ⟨(f i).val, by omega⟩
    have fa : f a = f i := Fin.ext (fixed a (by simp only [a]; omega))
    have ai := hf.1 fa
    have small : a.val + 3 < k := by simp only [a]; omega
    exact h (ai ▸ small)
  have leaf : ∃ a : Fin k, Pendant k a i := by
    by_cases first : i.val + 3 = k
    · exact ⟨z, .inl ⟨rfl, first⟩⟩
    by_cases second : i.val + 2 = k
    · exact ⟨u, .inr (.inl ⟨rfl, second⟩)⟩
    exact ⟨w, .inr (.inr ⟨rfl, by omega⟩)⟩
  obtain ⟨a, ha⟩ := leaf
  have small : a.val + 3 < k := by unfold Pendant at ha; omega
  have fa := fixed a small
  have e := map_adj hf a i (by omega) (.inr (.inl ha))
  unfold Adj Pendant at e
  unfold Pendant at ha
  omega

/-- In particular a different test length cannot occur inside this witness. -/
theorem noncontainment (hk : 9 ≤ k) (hm : 9 ≤ m) (hne : k ≠ m) :
    ¬ ∃ f : Fin k → Fin m, Copy (pattern m) f := by
  rintro ⟨f, hf⟩
  exact hne (rigid hk hm hf).1

variable {C : α → α → Hue} {D : β → β → Hue} {f : Fin k → α}

/-- No copy contains both endpoints of a blank pair. -/
theorem no_cross (hf : Copy C f) {x y : α} (hne : x ≠ y) (gap : C x y = blank) :
    ¬ (x ∈ Set.range f ∧ y ∈ Set.range f) := by
  rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
  have hij : i ≠ j := fun e => hne (congrArg f e)
  exact hij ((pattern_blank_iff i j).mp ((hf.2 i j hij).symm.trans gap))

/-- Also applies to extensions glued over a common base. Only pairs
between the two exclusive parts need to be blank. -/
theorem Copy.one_side (hf : Copy C f) {A B : Set α}
    (cover : ∀ x, x ∈ A ∨ x ∈ B)
    (gap : ∀ x ∈ A, x ∉ B → ∀ y ∈ B, y ∉ A → C x y = blank) :
    Set.range f ⊆ A ∨ Set.range f ⊆ B := by
  by_cases ha : Set.range f ⊆ A
  · exact .inl ha
  right
  intro x hx
  by_contra hxb
  have hxa := (cover x).resolve_right hxb
  apply ha
  intro y hy
  by_contra hya
  exact no_cross hf (x := x) (y := y) (fun e => hya (e ▸ hxa))
    (gap x hxa hxb y ((cover y).resolve_left hya) hya) ⟨hx, hy⟩

/-- Pull a copy back along a colour-preserving map covering its vertices. -/
theorem Copy.factor (hf : Copy C f) (e : β → α)
    (he : ∀ x y, x ≠ y → C (e x) (e y) = D x y) (h : Set.range f ⊆ Set.range e) :
    ∃ g : Fin k → β, Copy D g ∧ f = e ∘ g := by
  have lift (i : Fin k) : ∃ x, e x = f i := h ⟨i, rfl⟩
  choose g hg using lift
  have inj : Function.Injective g := by
    intro i j hij
    apply hf.1
    rw [← hg i, ← hg j, hij]
  refine ⟨g, ⟨inj, ?_⟩, funext fun i => (hg i).symm⟩
  intro i j hij
  rw [← he _ _ (inj.ne hij), hg, hg, hf.2 i j hij]

/-- In any ambient colouring, containment of two witnesses forces
agreement of their ordered enumerations, even on the owner positions. -/
theorem Copy.range_rigid (hk : 9 ≤ k) (hm : 9 ≤ m) {g : Fin m → α}
    (hf : Copy C f) (hg : Copy C g) (sub : Set.range f ⊆ Set.range g) :
    ∃ h : k = m, f = g ∘ Fin.cast h := by
  obtain ⟨u, hu, rfl⟩ := hf.factor g hg.2 sub
  obtain ⟨h, fixed⟩ := rigid hk hm hu
  exact ⟨h, congrArg (g ∘ ·) (funext fun i => Fin.ext (fixed i))⟩

/-- Add a disjoint coloured block with blank pairs to all outsiders. -/
def glue (C : α → α → Hue) (D : β → β → Hue) : α ⊕ β → α ⊕ β → Hue
  | .inl x, .inl y => C x y
  | .inr x, .inr y => D x y
  | _, _ => blank

theorem glue_symm (hc : ∀ x y, C x y = C y x) (hd : ∀ x y, D x y = D y x)
    (x y : α ⊕ β) : glue C D x y = glue C D y x := by
  cases x <;> cases y
  · exact hc _ _
  · rfl
  · rfl
  · exact hd _ _

theorem copy_glue_iff {g : Fin k → α ⊕ β} :
    Copy (glue C D) g ↔
      (∃ u, Copy C u ∧ g = Sum.inl ∘ u) ∨ (∃ v, Copy D v ∧ g = Sum.inr ∘ v) := by
  constructor
  · intro hg
    have sides : Set.range g ⊆ Set.range Sum.inl ∨ Set.range g ⊆ Set.range Sum.inr := by
      apply hg.one_side
      · rintro (x | y)
        · exact .inl ⟨x, rfl⟩
        · exact .inr ⟨y, rfl⟩
      · rintro _ ⟨x, rfl⟩ _ _ ⟨y, rfl⟩ _
        rfl
    exact sides.imp (hg.factor Sum.inl (fun _ _ _ => rfl))
      (hg.factor Sum.inr (fun _ _ _ => rfl))
  · rintro (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨Sum.inl_injective.comp hu.1, hu.2⟩
    · exact ⟨Sum.inr_injective.comp hv.1, hv.2⟩

/-- Adding a fresh witness produces exactly one new ordered copy among
all lengths at least nine. Hence it reports precisely the intended owners. -/
theorem copy_add_pattern_iff (hk : 9 ≤ k) (hm : 9 ≤ m) {g : Fin k → α ⊕ Fin m} :
    Copy (glue C (pattern m)) g ↔
      (∃ u, Copy C u ∧ g = Sum.inl ∘ u) ∨
      (∃ h : k = m, g = Sum.inr ∘ Fin.cast h) := by
  rw [copy_glue_iff]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨h, fixed⟩ := rigid hk hm hv
    exact ⟨h, congrArg (Sum.inr ∘ ·) (funext fun i => Fin.ext (fixed i))⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨id, ⟨Function.injective_id, fun _ _ _ => rfl⟩, rfl⟩

end VCSimpler.FO.Colour
