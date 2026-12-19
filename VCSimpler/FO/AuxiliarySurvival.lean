module

public import VCSimpler.FO.AuxiliaryAxioms
public import VCSimpler.FO.AuxiliaryFiniteClosure

/-! # Edges along a path

The input vertices form a finite light set U. Take V to consist of the
vertices on the defined images. The block clause implies that there
are no extra edges on V. Thus an edge lost in this step strictly
decreases the number of edges. -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language Finset

variable {M : Type} [lang.Structure M] [DecidableEq M]
  {n : ℕ} [NeZero n] {z : M} {U V A B : Finset M}

namespace Survival

def Moves (n : ℕ) [NeZero n] (z : M) (A B : Finset M) : Prop :=
  ∃ a y, DefinedTransfer n z a y ∧ univ.image a = A ∧ univ.image y = B

/-- The next vertex set contains exactly the vertices of defined images. -/
def Step (n : ℕ) [NeZero n] (z : M) (U V : Finset M) : Prop :=
  ∀ x, x ∈ V ↔ ∃ a y, DefinedTransfer n z a y ∧ Set.range a ⊆ ↑U ∧ x ∈ Set.range y

section Lists
omit [lang.Structure M]

lemma range_image {k : ℕ} (a : Fin k → M) : (↑(univ.image a) : Set M) = Set.range a := by
  ext
  simp

lemma sub_image {k : ℕ} (a : Fin k → M) :
    univ.image a ⊆ U ↔ Set.range a ⊆ ↑U := by
  rw [← coe_subset, range_image]

lemma perm_of_image {k : ℕ} {a b : Fin k → M}
    (hb : Function.Injective b) (eq : univ.image a = univ.image b) :
    ∃ σ : Equiv.Perm (Fin k), b = a ∘ σ := by
  have same : Set.range b = Set.range a := by rw [← range_image, ← eq, range_image]
  have ex (i) : ∃ j, a j = b i := same.le (Set.mem_range_self i)
  choose f hf using ex
  have inj : Function.Injective f :=
    fun i j e => hb (by rw [← hf, e, hf])
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), funext fun i => (hf i).symm⟩

end Lists

variable (l : Laws M)

section Data
omit [DecidableEq M]

include l in
lemma source {a y} (d : DefinedTransfer n z a y) :
    MapClause.Listed n a (l.order.value 1) := by
  obtain ⟨t, _, ht, ha, _⟩ := (l.maps n).typed _ _ _ d.1
  exact (l.order.threshold_iff 1 t).mp ht ▸ ha

include l in
lemma target {a y} (d : DefinedTransfer n z a y) :
    MapClause.Listed (n+1) y (l.order.value 1) :=
  (((l.maps n).defined_iff l.order).mp d).2

end Data

include l in
theorem Moves.unique {B' : Finset M} (h : Moves n z A B) (h' : Moves n z A B') :
    B = B' := by
  obtain ⟨a,y,d,rfl,rfl⟩ := h
  obtain ⟨a',y',d',eq,rfl⟩ := h'
  obtain ⟨σ,rfl⟩ := perm_of_image (source l d').2.2 eq.symm
  obtain ⟨τ,rfl⟩ := ((l.maps n).transfer_iff d.1 σ y').mp d'.1
  apply coe_injective
  rw [range_image, range_image, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]

section Images
omit [DecidableEq M]

theorem Step.covers (h : Step n z U V) : ImageCover n z ↑U ↑V := by
  intro x hx
  obtain ⟨a,y,d,ha,hx⟩ := (h x).mp hx
  exact ⟨a,y,d,ha,fun t ht => (h t).mpr ⟨a,y,d,ha,ht⟩,hx⟩

include l in
theorem Step.vertices (h : Step n z U V) (x : M) (hx : x ∈ V) : Vertex n x := by
  obtain ⟨_,_,d,_,i,rfl⟩ := (h x).mp hx
  exact (target l d).2.1 i

end Images

theorem Step.output (h : Step n z U V) (ha : A ⊆ U) (d : Moves n z A B) : B ⊆ V := by
  obtain ⟨a,y,d,rfl,rfl⟩ := d
  exact (sub_image y).mpr fun x hx => (h x).mpr ⟨a,y,d,(sub_image a).mp ha,hx⟩

open scoped Classical
noncomputable def domain (n : ℕ) [NeZero n] (z : M) (U : Finset M) :=
  (edgesOn l.toLocalLaws n U).filter fun A => ∃ B, Moves n z A B

theorem mem_domain : A ∈ domain l n z U ↔ A ⊆ U ∧ ∃ B, Moves n z A B := by
  rw [domain, mem_filter]
  refine ⟨fun h => ⟨((mem_edgesOn l.toLocalLaws).mp h.1).1,h.2⟩,?_⟩
  rintro ⟨ss,B,m⟩
  refine ⟨?_,B,m⟩
  obtain ⟨a,y,d,rfl,rfl⟩ := m
  exact (mem_edgesOn l.toLocalLaws).mpr ⟨ss,a,(source l d).1,rfl⟩

theorem domain_sub : domain l n z U ⊆ edgesOn l.toLocalLaws n U :=
  filter_subset _ _

omit [NeZero n] in
private theorem enumerate {α : Type} (F : Finset α) (le : F.card ≤ n) (ne : F.Nonempty) :
    ∃ x : Fin n → α, ∀ a, a ∈ F ↔ ∃ i, x i = a := by
  let _ := ne.to_subtype
  let f : F ↪ Fin n := F.equivFin.toEmbedding.trans (Fin.castLEEmb le)
  refine ⟨fun i => (Function.invFun f i).val, fun a => ⟨fun ha => ?_, ?_⟩⟩
  · exact ⟨f ⟨a,ha⟩,congrArg Subtype.val (Function.leftInverse_invFun f.injective _)⟩
  · rintro ⟨i,rfl⟩
    exact (Function.invFun f i).property

/-- Padding the family of defined inputs to length n exhausts the
support on the output side. This step uses the S3 cardinal bound. -/
theorem Step.lists (step : Step n z U V) (vert : ∀ x ∈ U, Vertex (n-1) x)
    (light : LightSet (n-1) (U : Set M)) (ne : V.Nonempty) :
    ∃ (a : Family n (width n) M) (y : Family n (width (n+1)) M),
      (∀ i, DefinedTransfer n z (a i) (y i)) ∧
      Set.range (Function.uncurry a) ⊆ ↑U ∧ Set.range (Function.uncurry y) = ↑V ∧
      BlockTransport n z (l.order.value 1) a y := by
  have nonempty : (domain l n z U).Nonempty := by
    obtain ⟨x,hx⟩ := ne
    obtain ⟨a,y,d,ha,_⟩ := (step x).mp hx
    exact ⟨_,(mem_domain l).mpr ⟨(sub_image _).mpr ha,_,a,y,d,rfl,rfl⟩⟩
  have bound := (card_le_card (domain_sub (n := n) (U := U) (z := z) l)).trans
    (edgesOn_bound l.toLocalLaws U vert light)
  obtain ⟨es,hes⟩ := enumerate _ bound nonempty
  have entries (i) : ∃ a y, DefinedTransfer n z a y ∧ univ.image a = es i := by
    obtain ⟨_,_,a,y,d,e,_⟩ := (mem_domain l).mp ((hes _).mpr ⟨i,rfl⟩)
    exact ⟨a,y,d,e⟩
  choose a y d e using entries
  have sub (i) : univ.image (a i) ⊆ U :=
    (mem_domain l).mp ((hes _).mpr ⟨i,(e i).symm⟩) |>.1
  have sa : Set.range (Function.uncurry a) ⊆ ↑U := by
    rintro _ ⟨⟨i,j⟩, rfl⟩
    exact (sub_image _).mp (sub i) (Set.mem_range_self j)
  have sy : Set.range (Function.uncurry y) = ↑V := by
    ext x
    constructor
    · rintro ⟨⟨i,j⟩, rfl⟩
      exact (step _).mpr ⟨_,_,d i,(sub_image _).mp (sub i),Set.mem_range_self j⟩
    · intro hx
      obtain ⟨b,r,hb,bu,j,rfl⟩ := (step x).mp hx
      have dm : univ.image b ∈ domain l n z U :=
        (mem_domain l).mpr ⟨(sub_image _).mpr bu,_,_,_,hb,rfl,rfl⟩
      obtain ⟨i,hi⟩ := (hes _).mp dm
      have eq := Moves.unique l (z := z) (A := univ.image b) (n := n)
        (B := univ.image (y i)) ⟨_,_,d i,(e i).trans hi,rfl⟩
        (B' := univ.image r) ⟨_,_,hb,rfl,rfl⟩
      obtain ⟨k,_,hk⟩ := mem_image.mp (eq.symm ▸ mem_image_of_mem r (mem_univ j) :
        r j ∈ univ.image (y i))
      exact ⟨⟨i,k⟩,hk⟩
  refine ⟨a,y,d,sa,sy,(l.blocks n z _ _ a y (l.order.threshold_value _)
    (l.order.threshold_value _) d ?_).1⟩
  intro i j neq
  exact (l.weights.light_iff_pairs l.order vert).mp light _
    (sa (Set.mem_range_self i)) _ (sa (Set.mem_range_self j)) neq

theorem Step.no_extra (step : Step n z U V) (vert : ∀ x ∈ U, Vertex (n-1) x)
    (light : LightSet (n-1) (U : Set M)) (hbV : B ∈ edgesOn l.toLocalLaws (n+1) V) :
    ∃ A ∈ domain l n z U, Moves n z A B := by
  have ne : V.Nonempty := by
    have pos : 0 < B.card := by
      rw [edge_width l.toLocalLaws hbV]
      exact Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
    exact (card_pos.mp pos).mono ((mem_edgesOn l.toLocalLaws).mp hbV).1
  obtain ⟨a,y,_,sa,sy,_,onto,_⟩ := step.lists l vert light ne
  obtain ⟨bv,b,hb,rfl⟩ := (mem_edgesOn l.toLocalLaws).mp hbV
  have sup : Family.supported y b := ((sub_image _).mp bv).trans sy.ge
  obtain ⟨g, rfl⟩ := (Family.supported_iff ..).mp sup
  obtain ⟨f,hf⟩ := onto g hb
  have m : Moves n z (univ.image (Family.select a f)) (univ.image (Family.select y g)) := by
    refine ⟨_,_,?_,rfl,rfl⟩
    apply ((l.maps n).defined_iff l.order).mpr
    refine ⟨hf,hb,?_,(l.toLocalLaws.listed_edges (a := fun _ => Family.select y g) hb 0).1⟩
    exact fun i => step.vertices l _ (bv (mem_image_of_mem _ (mem_univ i)))
  exact ⟨_,(mem_domain l).mpr ⟨(sub_image _).mpr
    (Set.Subset.trans ((Family.supported_iff ..).mpr ⟨f,rfl⟩) sa),_,m⟩,m⟩

theorem Step.count (step : Step n z U V) (vert : ∀ x ∈ U, Vertex (n-1) x)
    (light : LightSet (n-1) (U : Set M)) :
    (edgesOn l.toLocalLaws (n+1) V).card ≤ (domain l n z U).card := by
  choose f fmem fmoves using fun B (h : B ∈ edgesOn l.toLocalLaws (n+1) V) =>
    step.no_extra l vert light h
  apply card_le_card_of_injOn (fun x => if hx : x ∈ edgesOn l.toLocalLaws (n+1) V then
      f x hx else ∅)
  · intro x hx
    simpa only [mem_coe, dite_eq_left (show x ∈ edgesOn l.toLocalLaws (n+1) V from hx)] using fmem x hx
  · intro x hx y hy eq
    change x ∈ edgesOn l.toLocalLaws (n+1) V at hx
    change y ∈ edgesOn l.toLocalLaws (n+1) V at hy
    simp only [dite_eq_left hx,dite_eq_left hy] at eq
    exact Moves.unique l (fmoves x hx) (eq.symm ▸ fmoves y hy)

/-- Equality of the edge counts forces every input edge to move.
Every output edge already has a preimage. -/
theorem Step.total_of_card (step : Step n z U V) (vert : ∀ x ∈ U, Vertex (n-1) x)
    (light : LightSet (n-1) (U : Set M))
    (card : (edgesOn l.toLocalLaws n U).card ≤ (edgesOn l.toLocalLaws (n+1) V).card) :
    ∀ A ∈ edgesOn l.toLocalLaws n U, ∃ B ∈ edgesOn l.toLocalLaws (n+1) V, Moves n z A B := by
  have eq := eq_of_subset_of_card_le (domain_sub (z := z) l) (card.trans (step.count l vert light))
  intro A hA
  obtain ⟨sub,B,m⟩ := (mem_domain l).mp (eq.symm ▸ hA)
  refine ⟨B, (mem_edgesOn l.toLocalLaws).mpr ⟨step.output sub m,?_⟩,m⟩
  obtain ⟨a,y,d,rfl,rfl⟩ := m
  exact ⟨y,(target l d).1,rfl⟩

/-- The relation itself induces the bijection. No choices of edge
enumerations are required in the conclusion. -/
def BijectiveStep (n : ℕ) [NeZero n] (z : M) (U V : Finset M) :=
  ∃ e : ↥(edgesOn l.toLocalLaws n U) ≃ ↥(edgesOn l.toLocalLaws (n+1) V),
    ∀ A B, Moves n z (Subtype.val A) (Subtype.val B) ↔ e A = B

theorem Step.bijective (step : Step n z U V) (vert : ∀ x ∈ U, Vertex (n-1) x)
    (light : LightSet (n-1) (U : Set M))
    (eq : (edgesOn l.toLocalLaws n U).card = (edgesOn l.toLocalLaws (n+1) V).card) :
    BijectiveStep l n z U V := by
  choose g hg mg using step.total_of_card l vert light eq.le
  let f : ↥(edgesOn l.toLocalLaws n U) → ↥(edgesOn l.toLocalLaws (n+1) V) :=
    fun a => ⟨g a a.property,hg a a.property⟩
  have mf (a) : Moves n z a.val (f a).val := mg a a.property
  have onto : Function.Surjective f := by
    intro b
    obtain ⟨A,hA,m⟩ := step.no_extra l vert light b.property
    let a : ↥(edgesOn l.toLocalLaws n U) := ⟨A,domain_sub l hA⟩
    exact ⟨a,Subtype.ext (Moves.unique l (mf a) m)⟩
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨onto,by simpa using eq⟩
  refine ⟨Equiv.ofBijective f bij,fun a b => ⟨fun m => Subtype.ext (Moves.unique l (mf a) m),?_⟩⟩
  rintro rfl
  exact mf a

omit [DecidableEq M] in
include l in
theorem exists_step (n : ℕ) [NeZero n] (z : M) (U : Finset M) : ∃ V, Step n z U V := by
  let S := FiniteClosure.images n {z} (U : Set M)
  have fin : S.Finite :=
    FiniteClosure.images_finite (l.maps n) (Set.finite_singleton _) U.finite_toSet
  refine ⟨fin.toFinset,fun x => ?_⟩
  rw [Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨z',hz,a,ha,y,d,hx⟩
    obtain rfl : z' = z := hz
    exact ⟨a,y,d,ha,hx⟩
  · rintro ⟨a,y,d,ha,hx⟩
    exact ⟨z,rfl,a,ha,y,d,hx⟩

omit [lang.Structure M] [DecidableEq M] in
private theorem eventual_count (f : ℕ → ℕ) {k : ℕ} (le : ∀ i ≥ k, f (i+1) ≤ f i) :
    ∃ m ≥ k, ∀ i ≥ m, f i = f (i+1) := by
  have ex : ∃ a, ∃ i ≥ k, f i = a := ⟨_,k,le_rfl,rfl⟩
  obtain ⟨m,km,hm⟩ := Nat.find_spec ex
  have fixed (i) (hi : m ≤ i) : f i = Nat.find ex := by
    induction i, hi using Nat.le_induction with
    | base => exact hm
    | succ i hi ih =>
      exact le_antisymm ((le i (km.trans hi)).trans ih.le)
        (Nat.find_min' ex ⟨_,km.trans (Nat.le_succ_of_le hi),rfl⟩)
  exact ⟨m,km,fun i hi => (fixed i hi).trans (fixed (i+1) (Nat.le_succ_of_le hi)).symm⟩

/-- After a finite initial segment the edge sets are carried bijectively
at every step, and every support has an admissible table. -/
theorem stabilize (cofinal : l.order.Cofinal) {start : ℕ}
    (z : ℕ → M) (U : ℕ → Finset M)
    (base : ∀ x ∈ U 0, Vertex start x)
    (step : ∀ i, Step (start+i+1) (z i) (U i) (U (i+1))) :
    ∃ k, ∀ i ≥ k, LightSet (start+i) (U i : Set M) ∧
      BijectiveStep l (start+i+1) (z i) (U i) (U (i+1)) ∧
      let W := (edgesOn l.toLocalLaws (start+i+1) (U i)).biUnion id
      Permitted admitted (readTable (index W) (thresholds l.toLocalLaws (start+i+1))) := by
  have v (i) : ∀ x ∈ U i, Vertex (start+i) x := by
    cases i with
    | zero => exact base
    | succ i => exact (step i).vertices l
  obtain ⟨k,h⟩ := eventually_light_of_image_covers l.order l.weights l.mapWeights
    cofinal (start := start) (S := fun i => ↑(U i)) (fun i => (U i).finite_toSet)
    (fun i => ⟨z i,(step i).covers⟩)
  let f := fun i => (edgesOn l.toLocalLaws (start+i+1) (U i)).card
  obtain ⟨m,km,fix⟩ := eventual_count f (k := k) (fun i hi =>
    ((step i).count l (v i) (h i hi)).trans (card_le_card (domain_sub l)))
  refine ⟨m,fun i hi => ?_⟩
  have hl := h i (km.trans hi)
  exact ⟨hl,(step i).bijective l (v i) hl (fix i hi),
    (supported_table l.toLocalLaws (n := start+i+1) (U i) (v i) hl).2.2⟩

/-- No hypothesis on the later sets. They are obtained by taking all
the defined images at the specified nodes, starting with the given U. -/
theorem propagation (cofinal : l.order.Cofinal) (start : ℕ) (z : ℕ → M)
    (base : ∀ x ∈ U, Vertex start x) :
    ∃ W : ℕ → Finset M, W 0 = U ∧
      (∀ i, Step (start+i+1) (z i) (W i) (W (i+1))) ∧
      ∃ k, ∀ i ≥ k, LightSet (start+i) (W i : Set M) ∧
        BijectiveStep l (start+i+1) (z i) (W i) (W (i+1)) ∧
        let S := (edgesOn l.toLocalLaws (start+i+1) (W i)).biUnion id
        Permitted admitted (readTable (index S) (thresholds l.toLocalLaws (start+i+1))) := by
  choose next h using fun i V => exists_step l (start+i+1) (z i) V
  let W : ℕ → Finset M := Nat.rec U next
  have hw (i) : Step (start+i+1) (z i) (W i) (W (i+1)) := h i (W i)
  exact ⟨W,rfl,hw,stabilize l cofinal z W base hw⟩

end Survival
end VCSimpler.FO.Auxiliary
