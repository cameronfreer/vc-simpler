module

public import VCSimpler.Adjoin

/-! # Meeting all requests on countably many old nodes -/

@[expose] public section

namespace VCSimpler.UncountableModel

open Chart Ordinal Set

variable {w : Level} {X : Type*} {K : ℕ∞} {S : Set (Node w X K)}

def Accepts (A : Node w X K) (D : Chart (Fin (A.n+1)) w.ξ) (B : Node w X K) :=
  ∃ f : Fin (A.n+1) ↪ Fin B.n, D.Embeds B.c f ∧ ∀ i, B.pt (f (Fin.castAdd 1 i)) = A.pt i

theorem Good.fresh (hs : Good S) (e : Iio first ≃ X) :
    ∃ x, ∀ A ∈ S, x ∉ range A.pt := by
  by_contra! no
  have small := hs.count.biUnion (fun A _ => countable_range A.pt)
  have all : (univ : Set X).Countable := small.mono fun x _ => by
    obtain ⟨A,ha,hx⟩ := no x
    exact mem_iUnion₂.mpr ⟨A,ha,hx⟩
  have := countable_univ_iff.mp all
  have cnt : (Iio first).Countable := countable_coe_iff.mp e.injective.countable
  exact TauCeti.not_countable_Ico_omega_one (omega_pos 1) (cnt.mono Ico_subset_Iio_self)

theorem Good.realize (hs : Good S) (e : Iio first ≃ X) {A : Node w X K} (h : A ∈ S)
    {D : Chart (Fin (A.n+1)) w.ξ} (hd : A.c.Embeds D (Fin.castAddEmb 1)) (le : D.topGrade ≤ K) :
    ∃ T, Good T ∧ S ⊆ T ∧ ∃ B ∈ T, Accepts A D B := by
  obtain ⟨x,hx⟩ := hs.fresh e
  let E : A.Extra x := ⟨D,hd,le,hx A h⟩
  obtain ⟨T,ht,st,mem⟩ := hs.adjoin h hx E
  refine ⟨T,ht,st,E.node,mem,Function.Embedding.refl _,?_,?_⟩
  · change D.Embeds D (Function.Embedding.refl _)
    exact ⟨by simp,by simp,by simp,fun _ => rfl⟩
  · exact fun i => Fin.append_left A.pt (fun _ : Fin 1 => x) i

/-- The exact side condition for adjoining a point. -/
theorem small_point (seed : 0 < w.ξ ∨ 1 ≤ K) :
    ∃ D : Chart (Fin 1) w.ξ, (D.topGrade : ℕ∞) ≤ K := by
  rcases seed with pos|one
  · let D := Uniform.departing (Fin 1) 1 pos
    have grade : D.topGrade = 0 := D.tables.grade_eq_zero_iff.mpr (by ext; simp [D,Uniform.departing,finalTop])
    exact ⟨D,by simp [grade]⟩
  · exact ⟨topPoint w.ξ 1,by simpa using one⟩

theorem Good.cover (hs : Good S) (seed : 0 < w.ξ ∨ 1 ≤ K) (x : X) :
    ∃ T, Good T ∧ S ⊆ T ∧ ∃ B ∈ T, x ∈ range B.pt := by
  by_cases old : ∃ B ∈ S, x ∈ range B.pt
  · exact ⟨S,hs,Subset.rfl,old⟩
  push Not at old
  obtain ⟨D,grade⟩ := small_point (w := w) seed
  let E : (Node.empty w X K).Extra x :=
    ⟨D,Generic.empty_embeds D (Fin.castAddEmb 1),grade,old _ hs.nil⟩
  obtain ⟨T,ht,st,mem⟩ := hs.adjoin hs.nil old E
  exact ⟨T,ht,st,E.node,mem,E.last⟩

theorem Good.meet {I : Type*} [Countable I] (hs : Good S) (Q : I → Node w X K → Prop)
    (dense : ∀ i T, Good T → S ⊆ T → ∃ U, Good U ∧ T ⊆ U ∧ ∃ B ∈ U, Q i B) :
    ∃ T, Good T ∧ S ⊆ T ∧ ∀ i, ∃ B ∈ T, Q i B := by
  classical
  cases isEmpty_or_nonempty I with
  | inl empty => exact ⟨S,hs,Subset.rfl,fun i => isEmptyElim i⟩
  | inr nonempty =>
  obtain ⟨f,hf⟩ := exists_surjective_nat I
  let State := {T : Set (Node w X K) // Good T ∧ S ⊆ T}
  have step (i) (s : State) : ∃ t : State, s.val ⊆ t.val ∧ ∃ B ∈ t.val, Q (f i) B := by
    obtain ⟨U,hu,su,h⟩ := dense (f i) _ s.property.1 s.property.2
    exact ⟨⟨U,hu,s.property.2.trans su⟩,su,h⟩
  let p (i : ℕ) : State := Nat.rec ⟨S,hs,Subset.rfl⟩ (fun i s => (step i s).choose) i
  let T i := (p i).val
  have mono : Monotone T := monotone_nat_of_le_succ fun i => (step i (p i)).choose_spec.1
  have st : S ⊆ ⋃ i, T i := (p 0).property.2.trans (subset_iUnion T 0)
  refine ⟨⋃ i, T i,⟨countable_iUnion (fun i => (p i).property.1.count),
    directedOn_iUnion mono.directed_le (fun i => (p i).property.1.dir),st hs.nil⟩,st,?_⟩
  intro i
  obtain ⟨j,rfl⟩ := hf i
  obtain ⟨B,hb,h⟩ := (step j (p j)).choose_spec.2
  exact ⟨B,mem_iUnion.mpr ⟨j+1,hb⟩,h⟩

def Handles (S T : Set (Node w X K)) (α : Iio first) :=
  ∀ A ∈ S, ∀ D : Chart (Fin (A.n+1)) w.ξ, (w.code _ D).val < α.val →
    A.c.Embeds D (Fin.castAddEmb 1) → D.topGrade ≤ K → ∃ B ∈ T, Accepts A D B

theorem Good.advance (hs : Good S) (seed : 0 < w.ξ ∨ 1 ≤ K) (e : Iio first ≃ X) (α : Iio first) :
    ∃ T, Good T ∧ S ⊆ T ∧ (∃ B ∈ T, e α ∈ range B.pt) ∧ Handles S T α := by
  let F (A : S) := {D : Chart (Fin (A.val.n+1)) w.ξ // (w.code _ D).val < α.val}
  have := hs.count.to_subtype
  have cnt (A : S) : Countable (F A) := by
    have := (Cardinal.countable_Iio_of_lt_omega_one α.property).to_subtype
    exact Function.Injective.countable (f := fun d : F A =>
      (⟨(w.code _ d.val).val,d.property⟩ : Iio α.val))
      fun _ _ h => Subtype.ext ((w.code _).injective (Subtype.ext (congrArg (fun t : Iio α.val => t.val) h)))
  let Q (i : Σ A, F A) (B : Node w X K) :=
    i.1.val.c.Embeds i.2.val (Fin.castAddEmb 1) →
    i.2.val.topGrade ≤ K → Accepts i.1.val i.2.val B
  obtain ⟨R,hr,sr,P,hp,x⟩ := hs.cover seed (e α)
  suffices dense : ∀ i T, Good T → R ⊆ T → ∃ U, Good U ∧ T ⊆ U ∧ ∃ B ∈ U, Q i B by
    obtain ⟨T,ht,rt,all⟩ := hr.meet Q dense
    refine ⟨T,ht,sr.trans rt,⟨P,rt hp,x⟩,?_⟩
    intro A ha D late hd small
    obtain ⟨B,hb,ok⟩ := all ⟨⟨A,ha⟩,D,late⟩
    exact ⟨B,hb,ok hd small⟩
  rintro ⟨A,D,late⟩ T ht rt
  by_cases ready : A.val.c.Embeds D (Fin.castAddEmb 1) ∧ D.topGrade ≤ K
  · obtain ⟨U,hu,tu,B,hb,ok⟩ := ht.realize e (rt (sr A.property)) ready.1 ready.2
    exact ⟨U,hu,tu,B,hb,fun _ _ => ok⟩
  exact ⟨T,ht,Subset.rfl,_,ht.nil,fun h g => (ready ⟨h,g⟩).elim⟩

end VCSimpler.UncountableModel
