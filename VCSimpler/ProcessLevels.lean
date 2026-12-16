module

public import VCSimpler.RankSpectrum

/-! # Realized Scott processes

We represent a tuple type by its back-and-forth equivalence class among
pointed models of the sentence. Thus types can be compared across models
without choosing representatives for isomorphism classes. At each depth
we record the sets of realized types of injective tuples in all finite
arities, as in Larson's *Scott Processes*, Definitions 1.1 and 5.6.
-/

@[expose] public section

namespace VCSimpler.Scott

open TauCeti Reading Ordinal Cardinal

universe u

abbrev Pointed (n : ℕ) := Σ X : Model.{u}, Fin n → X.carrier

variable {n : ℕ} {β δ : Ordinal.{0}}

def tupleType (β : Ordinal.{0}) (p : Pointed.{u} n) : Set (Pointed.{u} n) :=
  {q | BFEquiv (L := chartLanguage) β n q.2 p.2}

theorem tupleType_eq {p q : Pointed.{u} n} :
    tupleType β p = tupleType β q ↔ BFEquiv (L := chartLanguage) β n p.2 q.2 := by
  constructor
  · intro eq
    show p ∈ tupleType β q
    rw [← eq]
    exact BFEquiv.refl _ _
  · intro h
    exact Set.ext fun _ => ⟨fun e => BFEquiv.trans e h, fun e => BFEquiv.trans e h.symm⟩

def level (X : Model.{u}) (β : Ordinal.{0}) (n : ℕ) : Set (Set (Pointed.{u} n)) :=
  (fun a : Fin n → X.carrier => tupleType β ⟨X,a⟩) '' {a | Function.Injective a}

private theorem injective_right {X Y : Model.{u}} {a : Fin n → X.carrier}
    {b : Fin n → Y.carrier} (h : BFEquiv (L := chartLanguage) β n a b)
    (inj : Function.Injective a) : Function.Injective b :=
  fun i j e => inj (((BFEquiv.zero.mp (h.mono bot_le)).eq_iff i j).mpr e)

/-- Repetitions add no information. Select one coordinate per value,
then use the equality pattern to restore all the original coordinates. -/
private theorem compress {X : Type u} (a : Fin n → X) :
    ∃ (m : ℕ) (i : Fin m → Fin n) (j : Fin n → Fin m),
      Function.Injective (a ∘ i) ∧ ∀ k, a (i (j k)) = a k := by
  classical
  let e := Fintype.equivFin (Set.range a)
  have onto : Function.Surjective (Set.rangeFactorization a) := Set.rangeFactorization_surjective
  let i := Function.surjInv onto ∘ e.symm
  have eq (k) : a (i k) = (e.symm k).val :=
    congrArg Subtype.val (Function.surjInv_eq onto _)
  refine ⟨_,i,e ∘ Set.rangeFactorization a,?_,?_⟩
  · intro k l h
    exact e.symm.injective (Subtype.ext (((eq k).symm.trans h).trans (eq l)))
  · intro k
    rw [eq,Function.comp_apply,Equiv.symm_apply_apply]
    rfl

/-- Vertical projection to depth β takes each pointed model in the given
type and closes under agreement at β. -/
def projectType (β : Ordinal.{0}) (t : Set (Pointed.{u} n)) : Set (Pointed.{u} n) :=
  ⋃ p ∈ t, tupleType β p

theorem project_tupleType (le : β ≤ δ) (p : Pointed.{u} n) :
    projectType β (tupleType δ p) = tupleType β p := by
  apply Set.Subset.antisymm
  · exact Set.iUnion₂_subset fun q h =>
      ((tupleType_eq (p := q) (q := p) (β := β)).mpr (BFEquiv.mono h le)).subset
  · exact Set.subset_biUnion_of_mem (u := tupleType β) (x := p)
      (show p ∈ tupleType δ p from BFEquiv.refl _ _)

/-- The process rank is the first depth at which the vertical projections
from the next level are injective in all arities (Larson, Definition 5.6). -/
theorem rank_le_iff_projection_injective (X : Model.{u}) (β : Ordinal.{0}) :
    processRank X.carrier ≤ Ordinal.lift.{u} β ↔
      ∀ n, Set.InjOn (projectType β) (level X (β + 1) n) := by
  rw [process_le, selfStabilizesCompletely_def]
  constructor
  · rintro h m _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩ eq
    rw [project_tupleType le_self_add, project_tupleType le_self_add] at eq
    exact tupleType_eq.mpr ((h m a b).mp (tupleType_eq.mp eq))
  · intro inj m a b
    refine ⟨fun e => ?_,fun e => e.mono le_self_add⟩
    obtain ⟨l,i,j,ha,rep⟩ := compress a
    have hb := injective_right (e.comp i) ha
    have same : BFEquiv (L := chartLanguage) (β + 1) l (a ∘ i) (b ∘ i) := by
      apply (tupleType_eq (p := ⟨X,a ∘ i⟩) (q := ⟨X,b ∘ i⟩)).mp
      apply inj l ⟨_,ha,rfl⟩ ⟨_,hb,rfl⟩
      rw [project_tupleType le_self_add, project_tupleType le_self_add]
      exact tupleType_eq.mpr (e.comp i)
    have ea : (a ∘ i) ∘ j = a := funext rep
    have eb : (b ∘ i) ∘ j = b := funext fun k =>
      ((BFEquiv.zero.mp (e.mono bot_le)).eq_iff _ _).mp (rep k)
    simpa only [ea,eb] using same.comp j

theorem level_subset_iff (X Y : Model.{u}) (β : Ordinal.{0}) :
    (∀ n, level X β n ⊆ level Y β n) ↔ LevelLE β X.carrier Y.carrier := by
  constructor
  · intro h m a
    obtain ⟨l,i,j,ha,rep⟩ := compress a
    obtain ⟨b,_,e⟩ := h l ⟨_,ha,rfl⟩
    have same : BFEquiv (L := chartLanguage) β l (a ∘ i) b := tupleType_eq.mp e.symm
    have ea : (a ∘ i) ∘ j = a := funext rep
    exact ⟨b ∘ j, by simpa only [ea] using same.comp j⟩
  · rintro h m _ ⟨a,ha,rfl⟩
    obtain ⟨b,e⟩ := h m a
    exact ⟨b,injective_right e ha,tupleType_eq.mpr e.symm⟩

/-- The sequence includes the first level witnessing stabilization. -/
def processThrough (δ : Ordinal.{0}) (X : Model.{u}) :=
  fun i : Set.Iic (δ + 1) => level X i.val

theorem processThrough_eq_iff {X Y : Model.{u}} (rank : AtRank δ X) (rank' : AtRank δ Y) :
    processThrough δ X = processThrough δ Y ↔
      PotentialIso (L := chartLanguage) X.carrier Y.carrier := by
  constructor
  · intro h
    have same (β : Ordinal.{0}) (le : β ≤ δ + 1) :
        LevelLE β X.carrier Y.carrier ∧ LevelLE β Y.carrier X.carrier := by
      have eq : level X β = level Y β := congrFun h ⟨β,le⟩
      exact ⟨(level_subset_iff ..).mp fun n => (congrFun eq n).subset,
        (level_subset_iff ..).mp fun n => (congrFun eq n).symm.subset⟩
    obtain ⟨ξ,_,⟨_,r⟩,stop⟩ := X.base.last_any
    obtain ⟨η,_,⟨_,s⟩,last⟩ := Y.base.last_any
    rcases le_total ξ η with e | e
    · exact (potential_iff_lists r (receiver_project s e) (.inl stop)).mpr
        (same _ (add_le_add_left (Ordinal.lift_le.mp ((reached_le_rank r).trans_eq rank)) 1))
    · exact (potential_iff_lists (receiver_project r e) s (.inr last)).mpr
        (same _ (add_le_add_left (Ordinal.lift_le.mp ((reached_le_rank s).trans_eq rank')) 1))
  · intro h
    funext i m
    exact Set.Subset.antisymm ((level_subset_iff ..).mpr (.of_potential h _) m)
      ((level_subset_iff ..).mpr (.of_potential h.symm _) m)

/-- Actual sequences of realized levels, with repetitions removed by taking the range. -/
def processesAt (δ : Ordinal.{0}) :=
  Set.range fun X : {X : Model.{u} // AtRank δ X} => processThrough δ X.val

theorem count_processes (δ : Ordinal.{0}) :
    #(processesAt.{u} δ) = if ω ≤ δ ∧ δ < ω_ 2 then ℵ₀ else 0 := by
  let f (q : Classes (AtRank.{u} δ)) : processesAt.{u} δ :=
    ⟨processThrough δ q.out.val, q.out, rfl⟩
  have inj : Function.Injective f := by
    intro a b e
    have h := (processThrough_eq_iff a.out.property b.out.property).mp (congrArg Subtype.val e)
    rw [← Quotient.out_eq a,← Quotient.out_eq b]
    exact Quotient.sound h
  have sur : Function.Surjective f := by
    rintro ⟨_,x,rfl⟩
    let q : Classes (AtRank.{u} δ) := ⟦x⟧
    exact ⟨q,Subtype.ext ((processThrough_eq_iff q.out.property x.property).mpr
      (Quotient.exact (Quotient.out_eq q)))⟩
  exact (mk_congr (Equiv.ofBijective f ⟨inj,sur⟩)).symm.trans (process_rank_spectrum δ)

end VCSimpler.Scott
