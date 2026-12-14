module

public import VCSimpler.FO.Diamond
public import Mathlib.Data.Fintype.Option
public import Mathlib.Basic.Countable.Basic
import Mathlib.Order.Ideal

/-! # One-point extension of directed diagrams and interpretation of the literals -/

@[expose] public section

namespace VCSimpler.FO.Diamond

open Cycle

variable {X X' Y Z I : Type}

/-- At a code of arity a the predicate reads only the first a base vertices.
Unused lengths can be assigned the constant true predicate. -/
abbrev Tests (X : Type) := (k : ℕ) → (Fin k → X) → Prop

/-- An isomorphism of the base structures respects the signed tests. -/
def Respects (T : Tests X) (U : Tests X') (e : X ≃ X') : Prop :=
  ∀ k, 4 ≤ k → ∀ v, T k v ↔ U k (e ∘ v)

variable {T : Tests X} {U : Tests X'} {e : X ≃ X'}

theorem Respects.symm (h : Respects T U e) : Respects U T e.symm := by
  intro k hk v
  simpa [Function.comp_def] using (h k hk (e.symm ∘ v)).symm

/-- The two-way arrows, one-way arrows and blanks are all part of a diagram. -/
def Copy {k : ℕ} (r : Y → Y → Prop) (f : Fin k → Y) : Prop :=
  Function.Injective f ∧ ∀ i j, r (f i) (f j) ↔ arc k i j

/-- No ordered pattern reports a false test. -/
def Allowed (T : Tests X) (M : Diagram X Y) : Prop :=
  ∀ k, 4 ≤ k → ∀ f : Fin k → Y, Copy M.arrow f → T k (M.baseOf ∘ f)

/-- Pull back the arrows and relabel the base vertices. -/
def Diagram.induce (M : Diagram X Y) (e : X ≃ X') (a : I → Y) : Diagram X' I where
  baseOf := e ∘ M.baseOf ∘ a
  arrow i j := M.arrow (a i) (a j)
  irrefl _ := M.irrefl _

variable {M : Diagram X Y} {N : Diagram X' Z}

theorem Allowed.induce (h : Allowed T M) (he : Respects T U e)
    {a : I → Y} (ha : Function.Injective a) : Allowed U (M.induce e a) := by
  intro k hk f hf
  apply (he k hk (M.baseOf ∘ (a ∘ f))).mp
  exact h k hk _ ⟨ha.comp hf.1, hf.2⟩

/-- Every allowed one-point diagram embeds over any given induced copy
of its old part. The point indexed by none is fresh by injectivity. -/
def Extension (T : Tests X) (N : Diagram X Z) : Prop :=
  ∀ (I : Type) [Finite I] (D : Diagram X (Option I)), Allowed T D →
    ∀ b : I → Z, Function.Injective b →
      (∀ i, N.baseOf (b i) = D.baseOf (some i)) →
      (∀ i j, N.arrow (b i) (b j) = D.arrow (some i) (some j)) →
      ∃ g : Option I → Z, Function.Injective g ∧ (∀ i, g (some i) = b i) ∧
        (∀ i, N.baseOf (g i) = D.baseOf i) ∧
        (∀ i j, N.arrow (g i) (g j) = D.arrow i j)

/-- A finite partial isomorphism over a specified base map. -/
structure Match (M : Diagram X Y) (N : Diagram X' Z) (e : X ≃ X') where
  idx : Type
  [finite : Finite idx]
  left : idx → Y
  right : idx → Z
  linj : Function.Injective left
  rinj : Function.Injective right
  bases : ∀ i, N.baseOf (right i) = e (M.baseOf (left i))
  arrows : ∀ i j, N.arrow (right i) (right j) = M.arrow (left i) (left j)

namespace Match

attribute [instance] finite

def empty (M : Diagram X Y) (N : Diagram X' Z) (e : X ≃ X') : Match M N e where
  idx := Empty
  left := Empty.elim
  right := Empty.elim
  linj i := nomatch i
  rinj i := nomatch i
  bases i := nomatch i
  arrows i := nomatch i

def flip (p : Match M N e) : Match N M e.symm where
  idx := p.idx
  left := p.right
  right := p.left
  linj := p.rinj
  rinj := p.linj
  bases i := by rw [p.bases, Equiv.symm_apply_apply]
  arrows i j := (p.arrows i j).symm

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
    ext p.idx (M.induce e a) (h.induce he ha) p.right p.rinj p.bases p.arrows
  let q : Match M N e :=
    { idx := Option p.idx, left := a, right := g, linj := ha, rinj := hg, bases := own, arrows := col }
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
      (∀ x, N.baseOf (F x) = e (M.baseOf x)) ∧
      (∀ x y, N.arrow (F x) (F y) = M.arrow x y) ∧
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
    exact ((c (k x)).bases (i x)).trans (congrArg (e ∘ M.baseOf) (hi x))
  · intro x y
    obtain ⟨n, a, b, rfl, rfl⟩ := pair x y
    rw [agree, agree, (c n).arrows]

/-- A countable allowed diagram embeds over any initial match. Only the
target needs the one-point extension property. -/
theorem embedding [Countable Y] (h : Allowed T M) (he : Respects T U e)
    (ext : Extension U N) (p : Match M N e) :
    ∃ F : Y → Z, Function.Injective F ∧
      (∀ x, N.baseOf (F x) = e (M.baseOf x)) ∧
      (∀ x y, N.arrow (F x) (F y) = M.arrow x y) ∧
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
    ∃ F : Y ≃ Z, (∀ x, N.baseOf (F x) = e (M.baseOf x)) ∧
      (∀ x y, N.arrow (F x) (F y) = M.arrow x y) ∧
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

/-- An isomorphism on the base lifts to the simple graphs, with the
possibility of prescribing a finite partial correspondence of diamonds. -/
theorem lift_iso [Countable Y] [Countable Z] (h : Allowed T M) (h' : Allowed U N)
    (he : Respects T U e) (ext : Extension T M) (ext' : Extension U N)
    (p : Match M N e := .empty M N e) :
    ∃ F : M.graph.Adj ≃r N.graph.Adj, (∀ x, F (.base x) = .base (e x)) ∧
      ∀ i, F (.b (p.left i)) = .b (p.right i) := by
  obtain ⟨g, hg, hg', hp⟩ := Match.iso h h' he ext ext' p
  exact ⟨M.liftIso N e g hg (fun i j => Iff.of_eq (hg' i j)),
    fun _ => rfl, fun i => congrArg Vertex.b (hp i)⟩

theorem Respects.refl (T : Tests X) : Respects T T (Equiv.refl X) :=
  fun _ _ _ => Iff.rfl

variable {k : ℕ} {v : Fin k → X}

/-- Rigidity is precisely the assertion needed to add one true pattern. -/
theorem pattern_allowed (hv : T k v) :
    Allowed T (⟨v, arc k, fun _ h => h.1 rfl⟩ : Diagram X (Fin k)) := by
  intro m hm f hf
  let g : arc m ↪r arc k := ⟨⟨f,hf.1⟩,fun {i j} => hf.2 i j⟩
  obtain ⟨rfl, hi⟩ := rigid hm g
  have eq : f = id := funext fun i => Fin.ext (hi i)
  subst f
  exact hv

/-- Extension forces the graph test to hold exactly for the prescribed reports. -/
theorem test_iff (h : Allowed T M) (ext : Extension T M) (hk : 4 ≤ k) :
    T k v ↔ ∃ f : Fin k → Y, Copy M.arrow f ∧ M.baseOf ∘ f = v := by
  constructor
  · intro hv
    obtain ⟨f,hinj,ho,hf,_⟩ := Match.embedding (pattern_allowed hv) (.refl T) ext
      (.empty _ _ _)
    exact ⟨f, ⟨hinj,fun i j => Iff.of_eq (hf i j)⟩, funext ho⟩
  · rintro ⟨f,hf,rfl⟩
    exact h k hk f hf

/-- For a code of arity r, the formula only has to specify the first r
base vertices. An arbitrary base vertex fills any unused positions, including for r = 0. -/
theorem literal_iff [Nonempty X] (h : Allowed T M) (ext : Extension T M)
    (hk : 4 ≤ k) {r : ℕ} (hr : r ≤ k) (P : (Fin r → X) → Prop)
    (code : ∀ w, T k w ↔ P (w ∘ Fin.castLE hr)) (u : Fin r → X) :
    P u ↔ ∃ f : Fin k → Y, Copy M.arrow f ∧ (M.baseOf ∘ f) ∘ Fin.castLE hr = u := by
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

/-- On two indices all choices of directions are permitted, since all
test patterns have at least four distinct indices. -/
theorem rich (ext : Extension T M) : M.Rich := by
  have small (D : Diagram X (Option Unit)) : Allowed T D := by
    intro l hl f hf
    have hc := Fintype.card_le_of_injective f hf.1
    simp only [Fintype.card_option, Fintype.card_fin, Fintype.card_unit] at hc
    omega
  let D (x : X) : Diagram X (Option Unit) :=
    ⟨fun _ => x, fun i j => i ≠ j, fun _ h => h rfl⟩
  constructor
  · intro x
    obtain ⟨f,hf,ho,_⟩ := Match.embedding (small (D x)) (.refl T) ext (.empty _ _ _)
    exact ⟨f none, f (some ()), ho _, ho _, hf.ne (by simp)⟩
  · intro u
    obtain ⟨f,_,old,_,har⟩ := ext Unit (D (M.baseOf u)) (small _) (fun _ => u)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => rfl)
      (fun _ _ => propext (iff_of_false (M.irrefl u) (by simp [D])))
    refine ⟨f none, ?_⟩
    have ha := (har none (some ())).mpr (by simp [D])
    rwa [old] at ha

end VCSimpler.FO.Diamond
