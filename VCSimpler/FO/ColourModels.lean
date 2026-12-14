module

public import VCSimpler.FO.Colour
public import Mathlib.Data.Fintype.Option
public import Mathlib.Basic.Countable.Basic
import Mathlib.Order.Ideal

/-! # Countable uniqueness over the owners for free three-colour extensions -/

@[expose] public section

namespace VCSimpler.FO.ColourModels

open Colour

variable {X X' Y Z I : Type}

/-- At a code of arity a the predicate reads only the first a owners.
Unused lengths can be assigned the constant true predicate. -/
abbrev Tests (X : Type) := (k : ℕ) → (Fin k → X) → Prop

/-- An isomorphism of the owner structures respects the signed tests. -/
def Respects (T : Tests X) (U : Tests X') (e : X ≃ X') : Prop :=
  ∀ k, 9 ≤ k → ∀ v, T k v ↔ U k (e ∘ v)

variable {T : Tests X} {U : Tests X'} {e : X ≃ X'}

theorem Respects.symm (h : Respects T U e) : Respects U T e.symm := by
  intro k hk v
  simpa [Function.comp_def] using (h k hk (e.symm ∘ v)).symm

structure Diagram (X Y : Type) where
  owner : Y → X
  colour : Y → Y → Hue
  symm : ∀ i j, colour i j = colour j i
  diag : ∀ i, colour i i = .blank

/-- No ordered pattern reports a false test. -/
def Allowed (T : Tests X) (M : Diagram X Y) : Prop :=
  ∀ k, 9 ≤ k → ∀ f : Fin k → Y, Copy M.colour f → T k (M.owner ∘ f)

/-- Pull back the colours and relabel the owners. -/
def Diagram.induce (M : Diagram X Y) (e : X ≃ X') (a : I → Y) : Diagram X' I where
  owner := e ∘ M.owner ∘ a
  colour i j := M.colour (a i) (a j)
  symm _ _ := M.symm _ _
  diag _ := M.diag _

variable {M : Diagram X Y} {N : Diagram X' Z}

theorem Allowed.induce (h : Allowed T M) (he : Respects T U e)
    {a : I → Y} (ha : Function.Injective a) : Allowed U (M.induce e a) := by
  intro k hk f hf
  apply (he k hk (M.owner ∘ (a ∘ f))).mp
  exact h k hk _ ⟨ha.comp hf.1, hf.2⟩

/-- Every allowed one-point diagram embeds over any given induced copy
of its old part. The point indexed by none is fresh by injectivity. -/
def Extension (T : Tests X) (N : Diagram X Z) : Prop :=
  ∀ (I : Type) [Finite I] (D : Diagram X (Option I)), Allowed T D →
    ∀ b : I → Z, Function.Injective b →
      (∀ i, N.owner (b i) = D.owner (some i)) →
      (∀ i j, N.colour (b i) (b j) = D.colour (some i) (some j)) →
      ∃ g : Option I → Z, Function.Injective g ∧ (∀ i, g (some i) = b i) ∧
        (∀ i, N.owner (g i) = D.owner i) ∧
        (∀ i j, N.colour (g i) (g j) = D.colour i j)

/-- A finite partial isomorphism over a specified owner map. -/
structure Match (M : Diagram X Y) (N : Diagram X' Z) (e : X ≃ X') where
  idx : Type
  [finite : Finite idx]
  left : idx → Y
  right : idx → Z
  linj : Function.Injective left
  rinj : Function.Injective right
  owners : ∀ i, N.owner (right i) = e (M.owner (left i))
  colours : ∀ i j, N.colour (right i) (right j) = M.colour (left i) (left j)

namespace Match

attribute [instance] finite

def empty (M : Diagram X Y) (N : Diagram X' Z) (e : X ≃ X') : Match M N e where
  idx := Empty
  left := Empty.elim
  right := Empty.elim
  linj i := nomatch i
  rinj i := nomatch i
  owners i := nomatch i
  colours i := nomatch i

def flip (p : Match M N e) : Match N M e.symm where
  idx := p.idx
  left := p.right
  right := p.left
  linj := p.rinj
  rinj := p.linj
  owners i := by rw [p.owners, Equiv.symm_apply_apply]
  colours i j := (p.colours i j).symm

instance : Preorder (Match M N e) where
  le p q := ∀ i, ∃ j, q.left j = p.left i ∧ q.right j = p.right i
  le_refl _ i := ⟨i, rfl, rfl⟩
  le_trans := by
    intro p q r hp hq i
    obtain ⟨j, hj, hj'⟩ := hp i
    obtain ⟨k, hk, hk'⟩ := hq j
    exact ⟨k, hk.trans hj, hk'.trans hj'⟩

theorem forth (h : Allowed T M) (he : Respects T U e) (ext : Extension U N)
    (p : Match M N e) (x : Y) : ∃ q : Match M N e, x ∈ Set.range q.left ∧ p ≤ q := by
  by_cases hx : x ∈ Set.range p.left
  · exact ⟨p, hx, le_rfl⟩
  let a : Option p.idx → Y := fun i => i.elim x p.left
  have ha : Function.Injective a := by
    rintro (_ | i) (_ | j) hij
    · rfl
    · exact (hx ⟨j, hij.symm⟩).elim
    · exact (hx ⟨i, hij⟩).elim
    · exact congrArg some (p.linj hij)
  obtain ⟨g, hg, old, own, col⟩ :=
    ext p.idx (M.induce e a) (h.induce he ha) p.right p.rinj p.owners p.colours
  let q : Match M N e :=
    { idx := Option p.idx, left := a, right := g, linj := ha, rinj := hg, owners := own, colours := col }
  exact ⟨q, ⟨none, rfl⟩, fun i => ⟨some i, rfl, old i⟩⟩

theorem back (h : Allowed U N) (he : Respects T U e) (ext : Extension T M)
    (p : Match M N e) (z : Z) : ∃ q : Match M N e, z ∈ Set.range q.right ∧ p ≤ q := by
  obtain ⟨q, hz, hq⟩ := forth h he.symm ext p.flip z
  refine ⟨q.flip, hz, fun i => ?_⟩
  obtain ⟨j, hj, hj'⟩ := hq i
  exact ⟨j, hj', hj⟩

/-- Take the union of an increasing chain covering the source. -/
private theorem limit (c : ℕ → Match M N e) (mono : Monotone c)
    (total : ∀ x, ∃ n, x ∈ Set.range (c n).left) :
    ∃ F : Y → Z, Function.Injective F ∧
      (∀ x, N.owner (F x) = e (M.owner x)) ∧
      (∀ x y, N.colour (F x) (F y) = M.colour x y) ∧
      ∀ n i, F ((c n).left i) = (c n).right i := by
  have lift (x : Y) : ∃ n, ∃ i, (c n).left i = x := total x
  choose k i hi using lift
  let F (x : Y) := (c (k x)).right (i x)
  have agree (n) (j) : F ((c n).left j) = (c n).right j := by
    let x := (c n).left j
    obtain ⟨a, ha, ha'⟩ := mono (le_max_left (k x) n) (i x)
    obtain ⟨b, hb, hb'⟩ := mono (le_max_right (k x) n) j
    have eq : a = b := (c _).linj (ha.trans ((hi x).trans hb.symm))
    exact ha'.symm.trans ((congrArg (c _).right eq).trans hb')
  have pair (x y : Y) : ∃ n, ∃ a b, (c n).left a = x ∧ (c n).left b = y := by
    obtain ⟨a, ha, _⟩ := mono (le_max_left (k x) (k y)) (i x)
    obtain ⟨b, hb, _⟩ := mono (le_max_right (k x) (k y)) (i y)
    exact ⟨_, a, b, ha.trans (hi x), hb.trans (hi y)⟩
  refine ⟨F, ?_, ?_, ?_, agree⟩
  · intro x y h
    obtain ⟨n, a, b, rfl, rfl⟩ := pair x y
    rw [agree, agree] at h
    exact congrArg (c n).left ((c n).rinj h)
  · intro x
    exact ((c (k x)).owners (i x)).trans (congrArg (e ∘ M.owner) (hi x))
  · intro x y
    obtain ⟨n, a, b, rfl, rfl⟩ := pair x y
    rw [agree, agree, (c n).colours]

/-- A countable allowed diagram embeds over any initial match. Only the
target needs the one-point extension property. -/
theorem embedding [Countable Y] (h : Allowed T M) (he : Respects T U e)
    (ext : Extension U N) (p : Match M N e) :
    ∃ F : Y → Z, Function.Injective F ∧
      (∀ x, N.owner (F x) = e (M.owner x)) ∧
      (∀ x y, N.colour (F x) (F y) = M.colour x y) ∧
      ∀ i, F (p.left i) = p.right i := by
  let _ := Encodable.ofCountable Y
  let D : Y → Order.Cofinal (Match M N e) := fun x =>
    ⟨{q | x ∈ Set.range q.left}, fun q => forth h he ext q x⟩
  obtain ⟨F, hinj, ho, hc, ha⟩ := limit (Order.sequenceOfCofinals p D)
    (Order.sequenceOfCofinals.monotone _ _)
    (fun x => ⟨_, Order.sequenceOfCofinals.encode_mem p D x⟩)
  exact ⟨F, hinj, ho, hc, ha 0⟩

/-- Alternating demands on the two sides give an isomorphism extending
the specified finite partial isomorphism. -/
theorem iso [Countable Y] [Countable Z] (h : Allowed T M) (h' : Allowed U N)
    (he : Respects T U e) (ext : Extension T M) (ext' : Extension U N)
    (p : Match M N e) :
    ∃ F : Y ≃ Z, (∀ x, N.owner (F x) = e (M.owner x)) ∧
      (∀ x y, N.colour (F x) (F y) = M.colour x y) ∧
      ∀ i, F (p.left i) = p.right i := by
  let _ := Encodable.ofCountable Y
  let _ := Encodable.ofCountable Z
  let D : Y ⊕ Z → Order.Cofinal (Match M N e)
    | .inl x => ⟨{q | x ∈ Set.range q.left}, fun q => forth h he ext' q x⟩
    | .inr z => ⟨{q | z ∈ Set.range q.right}, fun q => back h' he ext q z⟩
  let c := Order.sequenceOfCofinals p D
  obtain ⟨F, hinj, ho, hc, ha⟩ := limit c (Order.sequenceOfCofinals.monotone _ _)
    (fun x => ⟨_, Order.sequenceOfCofinals.encode_mem p D (.inl x)⟩)
  have surj : Function.Surjective F := by
    intro z
    have hit : ∃ n, z ∈ Set.range (c n).right :=
      ⟨_, Order.sequenceOfCofinals.encode_mem p D (.inr z)⟩
    obtain ⟨n, i, hi⟩ := hit
    exact ⟨_, (ha n i).trans hi⟩
  exact ⟨Equiv.ofBijective F ⟨hinj, surj⟩, ho, hc, ha 0⟩

end Match

/-- Every isomorphism of the owner structures lifts to their countable
free colourings. For fixed owners take the identity equivalence. -/
theorem lift_iso [Countable Y] [Countable Z] (h : Allowed T M) (h' : Allowed U N)
    (he : Respects T U e) (ext : Extension T M) (ext' : Extension U N) :
    ∃ F : Y ≃ Z, (∀ x, N.owner (F x) = e (M.owner x)) ∧
      ∀ x y, N.colour (F x) (F y) = M.colour x y := by
  obtain ⟨F, ho, hc, _⟩ := Match.iso h h' he ext ext' (.empty M N e)
  exact ⟨F, ho, hc⟩

theorem Respects.refl (T : Tests X) : Respects T T (Equiv.refl X) :=
  fun _ _ _ => Iff.rfl

/-- Adjoin an ordered pattern to an old diagram, with blank cross pairs. -/
def Diagram.addPattern (M : Diagram X Y) {k : ℕ} (v : Fin k → X) :
    Diagram X (Y ⊕ Fin k) where
  owner := Sum.elim M.owner v
  colour := glue M.colour (pattern k)
  symm := glue_symm M.symm pattern_symm
  diag i := by
    cases i with
    | inl x => exact M.diag x
    | inr j => exact (pattern_blank_iff j j).mpr rfl

variable {k : ℕ} {v : Fin k → X}

/-- Rigidity ensures that the only new report is the one requested. -/
theorem Allowed.addPattern (h : Allowed T M) (hk : 9 ≤ k) (hv : T k v) :
    Allowed T (M.addPattern v) := by
  intro m hm f hf
  rcases (copy_add_pattern_iff hm hk).mp hf with ⟨u, hu, rfl⟩ | ⟨rfl, rfl⟩
  · exact h m hm u hu
  · exact hv

/-- Every true report has a fresh witness, blank to a prescribed finite
induced subdiagram. The ambient colouring need not be countable. -/
theorem fresh_witness (h : Allowed T M) (ext : Extension T M) (hk : 9 ≤ k)
    (hv : T k v) [Finite I] (a : I → Y) (ha : Function.Injective a) :
    ∃ f : Fin k → Y, Copy M.colour f ∧ M.owner ∘ f = v ∧
      ∀ i j, f i ≠ a j ∧ M.colour (f i) (a j) = .blank := by
  let D := (M.induce (Equiv.refl X) a).addPattern v
  have hd : Allowed T D := (h.induce (.refl T) ha).addPattern hk hv
  let p : Match D M (Equiv.refl X) :=
    { idx := I
      left := Sum.inl
      right := a
      linj := Sum.inl_injective
      rinj := ha
      owners := fun _ => rfl
      colours := fun _ _ => rfl }
  obtain ⟨F, hinj, ho, hc, old⟩ := Match.embedding hd (.refl T) ext p
  refine ⟨F ∘ Sum.inr, ⟨hinj.comp Sum.inr_injective, fun i j _ => hc (.inr i) (.inr j)⟩,
    funext fun i => ho (.inr i), ?_⟩
  intro i j
  have eq : F (.inl j) = a j := old j
  rw [← eq]
  exact ⟨hinj.ne (by simp), hc (.inr i) (.inl j)⟩

/-- The existential colour test recovers the original truth predicate. -/
theorem test_iff (h : Allowed T M) (ext : Extension T M) (hk : 9 ≤ k) :
    T k v ↔ ∃ f : Fin k → Y, Copy M.colour f ∧ M.owner ∘ f = v := by
  constructor
  · intro hv
    obtain ⟨f, hf, eq, _⟩ := fresh_witness h ext hk hv (Empty.elim : Empty → Y)
      (fun i => nomatch i)
    exact ⟨f, hf, eq⟩
  · rintro ⟨f, hf, rfl⟩
    exact h k hk f hf

/-- For a code of arity r, the formula only has to specify the first r
owners. An arbitrary owner fills any unused positions, including for r = 0. -/
theorem literal_iff [Nonempty X] (h : Allowed T M) (ext : Extension T M)
    (hk : 9 ≤ k) {r : ℕ} (hr : r ≤ k) (P : (Fin r → X) → Prop)
    (code : ∀ w, T k w ↔ P (w ∘ Fin.castLE hr)) (u : Fin r → X) :
    P u ↔ ∃ f : Fin k → Y, Copy M.colour f ∧ (M.owner ∘ f) ∘ Fin.castLE hr = u := by
  constructor
  · intro hu
    let w := Function.extend (Fin.castLE hr) u (fun _ => Classical.arbitrary X)
    have inj : Function.Injective (Fin.castLE hr) := by
      intro i j he
      exact Fin.ext (congrArg (fun t : Fin k => t.val) he)
    have eq : w ∘ Fin.castLE hr = u := funext fun i =>
      inj.extend_apply u (fun _ => Classical.arbitrary X) i
    have hw : T k w := (code w).mpr (eq.symm ▸ hu)
    obtain ⟨f, hf, hf'⟩ := (test_iff h ext hk).mp hw
    exact ⟨f, hf, by rw [hf', eq]⟩
  · rintro ⟨f, hf, rfl⟩
    exact (code _).mp (h k hk f hf)

/-- Even without any positive reports, each owner has infinitely many
different points with all pairs blank. -/
theorem owner_sequence (ext : Extension T M) (x : X) :
    ∃ f : ℕ → Y, Function.Injective f ∧ (∀ n, M.owner (f n) = x) ∧
      ∀ n m, M.colour (f n) (f m) = .blank := by
  let D : Diagram X ℕ := ⟨fun _ => x, fun _ _ => .blank, fun _ _ => rfl, fun _ => rfl⟩
  have hd : Allowed T D := by
    intro m hm f hf
    let i : Fin m := ⟨0, by omega⟩
    let j : Fin m := ⟨1, by omega⟩
    have ne : i ≠ j := by simp [i, j]
    exact (ne ((pattern_blank_iff i j).mp (hf.2 i j ne).symm)).elim
  obtain ⟨f, hi, ho, hc, _⟩ := Match.embedding hd (.refl T) ext (.empty D M _)
  exact ⟨f, hi, ho, hc⟩

end VCSimpler.FO.ColourModels
