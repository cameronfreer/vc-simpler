module

public import VCSimpler.Segments
public import VCSimpler.Census

/-! # Truncating full processes at a nonzero limit

The distinguished segment is the one realized by models reaching the cut.
At ω the distinction is by reception, since even models stopping at a
finite stage have process rank at least ω. From ω₂ onwards no model
reaches the cut and every segment determines its entire process.
-/

@[expose] public section

namespace VCSimpler.Scott

open TauCeti Reading UncountableModel Ordinal Cardinal
open scoped Classical

universe u

/-- Agreement at every depth strictly below δ, in every finite arity. -/
abbrev LimitSegments (δ : Ordinal.{0}) := Quotient (initial.{u} δ)

namespace LimitSegments

variable {δ : Ordinal.{0}}

/-- Forget the levels starting at δ. -/
def truncate (δ : Ordinal.{0}) : AllProcesses.{u} → LimitSegments.{u} δ :=
  Quotient.map Subtype.val fun _ _ h _ _ =>
    ⟨.of_potential h _,.of_potential h.symm _⟩

@[simp] theorem truncate_mk (δ : Ordinal.{0}) (M : Model.{u}) :
    truncate δ ⟦⟨M,trivial⟩⟧ = ⟦M⟧ := rfl

theorem truncate_surjective (δ : Ordinal.{0}) : Function.Surjective (truncate.{u} δ) := by
  intro p
  exact ⟨⟦⟨p.out,trivial⟩⟧,Quotient.out_eq p⟩

theorem truncate_bijective (lim : Order.IsSuccLimit δ) (big : ω_ 2 ≤ δ) :
    Function.Bijective (truncate.{u} δ) := by
  refine ⟨?_,truncate_surjective δ⟩
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  rintro ⟨M,_⟩ ⟨N,_⟩ eq
  exact Quotient.sound (((initial_iff lim M N).mp (Quotient.exact eq)).resolve_right
    fun h => misses_second (h.1.below big))

/-- Segments with a representative reaching the cut. -/
def high (δ : Ordinal.{0}) : Set (LimitSegments.{u} δ) :=
  {p | ∃ M : Model.{u}, Reaches M.carrier δ ∧ ⟦M⟧ = p}

/-- The test for reaching the cut is independent of the representative.
A terminal record strictly below the cut would transfer to the other model. -/
theorem mem_high_iff (lim : Order.IsSuccLimit δ) (M : Model.{u}) :
    (⟦M⟧ : LimitSegments δ) ∈ high δ ↔ Reaches M.carrier δ := by
  refine ⟨?_,fun h => ⟨M,h,rfl⟩⟩
  rintro ⟨N,reach,eq⟩
  rcases (initial_iff lim N M).mp (Quotient.exact eq) with iso | both
  · apply M.base.to_cut
    rintro ξ lt ⟨_,r⟩
    by_contra stop
    obtain ⟨_,rec⟩ := terminal_record r stop
    obtain ⟨_,s⟩ := reach.below lt.le
    exact (rec.transfer r s iso.symm).terminal s (reach.below (Order.succ_le_of_lt lt))
  · exact both.2

theorem high_count (lim : Order.IsSuccLimit δ) :
    #(high.{u} δ) = if δ < ω_ 2 then 1 else 0 := by
  split
  · rename_i lt
    obtain ⟨s⟩ := samples.{u} ⟨δ,lim.pos,lt⟩ 0
    have : Nonempty (high.{u} δ) := ⟨⟦s.X⟧,s.X,⟨_,s.recv⟩,rfl⟩
    have : Subsingleton (high.{u} δ) := by
      constructor
      rintro ⟨_,M,h,rfl⟩ ⟨_,N,k,rfl⟩
      exact Subtype.ext (Quotient.sound ((initial_iff lim M N).mpr (.inr ⟨h,k⟩)))
    exact mk_eq_one _
  · rename_i big
    apply mk_eq_zero_iff.mpr
    constructor
    rintro ⟨_,M,h,_⟩
    exact misses_second (h.below (le_of_not_gt big))

/-- A strictly increasing family of stages gives distinct zero-bound
samples in any coding that distinguishes their full processes. -/
private theorem samples_le {α : Ordinal.{0}} {Y : Type (u+1)}
    (w : Set.Iio α → Stage) (mono : StrictMono (fun i => (w i).ξ))
    (s : ∀ i, Sample.{u} (w i).ξ 0) (f : Set.Iio α → Y)
    (same : ∀ i j, f i = f j →
      PotentialIso (L := chartLanguage) (s i).X.carrier (s j).X.carrier) :
    Cardinal.lift.{u+1} α.card ≤ #Y := by
  have inj : Function.Injective f := by
    intro i j eq
    have p := same i j eq
    rcases lt_trichotomy i j with lt | e | lt
    · exact ((s i).distinct (s j) (mono lt) ENat.zero_ne_top p).elim
    · exact e
    · exact ((s j).distinct (s i) (mono lt) ENat.zero_ne_top p.symm).elim
  apply Cardinal.lift_le.{1,_}.mp
  simpa only [cardinalMk_Iio,Cardinal.lift_lift] using lift_mk_le_lift_mk_of_injective inj

/-- Full potential-isomorphism classes extending the specified segment. -/
abbrev Extensions (p : LimitSegments.{u} δ) :=
  {q : AllProcesses.{u} // truncate δ q = p}

/-- The distinguished segment has as many extensions as there are processes.
Every other segment has a unique extension. -/
theorem fibre_count (lim : Order.IsSuccLimit δ) (p : LimitSegments.{u} δ) :
    #(Extensions p) = if p ∈ high δ then ℵ_ 2 else 1 := by
  split
  · rename_i hp
    obtain ⟨M,h,rfl⟩ := hp
    have lt : δ < ω_ 2 := lt_of_not_ge fun le => misses_second (h.below le)
    apply le_antisymm ((mk_subtype_le _).trans all_processes_le)
    let I := Set.Iio (ω_ (2 : Ordinal.{0}))
    let w (i : I) : Stage := ⟨δ + i.val,lim.pos.trans_le le_self_add,
      isPrincipal_add_omega 2 lt i.property⟩
    let s (i : I) := Classical.choice (samples.{u} (w i) 0)
    let f (i : I) : Extensions (⟦M⟧ : LimitSegments δ) :=
      ⟨⟦⟨(s i).X,trivial⟩⟧,Quotient.sound ((initial_iff lim (s i).X M).mpr
        (.inr ⟨⟨_,receiver_project (s i).recv le_self_add⟩,h⟩))⟩
    have mono : StrictMono (fun i => (w i).ξ) :=
      fun _ _ lt => add_lt_add_of_le_of_lt le_rfl lt
    have bound := samples_le w mono s f fun _ _ eq => Quotient.exact (congrArg Subtype.val eq)
    simpa using bound
  · rename_i low
    induction p using Quotient.inductionOn with
    | _ M =>
      have miss := mt (mem_high_iff lim M).mpr low
      let q : AllProcesses.{u} := ⟦⟨M,trivial⟩⟧
      have unique (r : AllProcesses.{u}) (eq : truncate δ r = ⟦M⟧) : r = q := by
        induction r using Quotient.inductionOn with
        | _ x => exact Quotient.sound (((initial_iff lim x.val M).mp
            (Quotient.exact eq)).resolve_right (fun h => miss h.2))
      refine @mk_eq_one _ ?_ ⟨q,rfl⟩
      exact ⟨fun x y => Subtype.ext ((unique x x.property).trans (unique y y.property).symm)⟩

theorem fibre_count_mk (lim : Order.IsSuccLimit δ) (M : Model.{u}) :
    #{q : AllProcesses.{u} // truncate δ q = ⟦M⟧} =
      if Reaches M.carrier δ then ℵ_ 2 else 1 := by
  rw [← mem_high_iff lim M]
  exact fibre_count lim ⟦M⟧

/-- Exactly one segment branches below ω₂, and none from ω₂ onwards. -/
theorem large_fibres_count (lim : Order.IsSuccLimit δ) :
    #{p : LimitSegments.{u} δ // #(Extensions p) = ℵ_ 2} =
      if δ < ω_ 2 then 1 else 0 := by
  have ne : (1 : Cardinal.{u+1}) ≠ ℵ_ 2 := (one_lt_aleph0.trans_le (aleph0_le_aleph _)).ne
  have eq : {p : LimitSegments.{u} δ | #(Extensions p) = ℵ_ 2} = high δ := by
    ext p
    rw [Set.mem_ofPred_eq,fibre_count lim]
    by_cases h : p ∈ high δ <;> simp [h,ne]
  exact (congrArg (fun s : Set (LimitSegments.{u} δ) => #s) eq).trans (high_count lim)

/-- A segment is specified by a stage below δ and a terminal tag,
with a single extra code for all models reaching δ. -/
private theorem count_le (lim : Order.IsSuccLimit δ) :
    #(LimitSegments.{u} δ) ≤ min (Cardinal.lift.{u+1} δ.card) (ℵ_ 2) := by
  refine le_min ?_ ((mk_le_of_surjective (truncate_surjective δ)).trans all_processes_le)
  have spec (p : LimitSegments.{u} δ) :
      ∃ k : Option (δ.ToType × Tag), match k with
      | none => Reaches p.out.carrier δ
      | some (i,t) => Describes p.out.carrier i.toOrd.val t := by
    obtain ⟨ξ,_,_,t,d⟩ := description p.out.base
    rcases lt_or_ge ξ δ with lt | ge
    · refine ⟨some (Ordinal.ToType.mk ⟨ξ,lt⟩,t),?_⟩
      simpa [Ordinal.ToType.toOrd] using d
    · obtain ⟨_,r,_⟩ := d
      exact ⟨none,_,receiver_project r ge⟩
  choose code witness using spec
  have inj : Function.Injective code := by
    intro p q eq
    have a := witness p
    have b := witness q
    rw [eq] at a
    rw [← Quotient.out_eq p,← Quotient.out_eq q]
    apply Quotient.sound
    apply (initial_iff lim p.out q.out).mpr
    cases h : code q with
    | none => rw [h] at a b; exact .inr ⟨a,b⟩
    | some z =>
      rw [h] at a b
      obtain ⟨_,r,_,ha,e⟩ := (show Describes p.out.carrier z.1.toOrd.val z.2 from a)
      obtain ⟨_,s,_,hb,f⟩ := (show Describes q.out.carrier z.1.toOrd.val z.2 from b)
      exact .inl (potential_of_tag r s ha hb (e.trans f.symm))
  have h := lift_mk_le_lift_mk_of_injective inj
  rw [Cardinal.lift_uzero] at h
  apply h.trans
  apply Cardinal.lift_le.mpr
  rw [mk_option,← mul_def,mk_toType]
  have big := aleph0_le_card.mpr (omega0_le_of_isSuccLimit lim)
  exact add_le_of_le big (mul_le_of_le big le_rfl (mk_le_aleph0.trans big))
    (one_le_aleph0.trans big)

/-- Already the segments with a unique full extension realize the entire
cardinal lower bound. Use the zero-bound samples at successor stages. -/
theorem singleton_fibres_count (lim : Order.IsSuccLimit δ) :
    #{p : LimitSegments.{u} δ // #(Extensions p) = 1} =
      min (Cardinal.lift.{u+1} δ.card) (ℵ_ 2) := by
  apply le_antisymm ((mk_subtype_le _).trans (count_le lim))
  let I := Set.Iio (min δ (ω_ 2))
  let w (i : I) : Stage := ⟨Order.succ i.val,bot_lt_of_lt (Order.lt_succ _),
    (isSuccLimit_omega 2).succ_lt (lt_min_iff.mp i.property).2⟩
  have mono : StrictMono (fun i => (w i).ξ) := fun _ _ lt => Order.succ_lt_succ lt
  let s (i : I) := Classical.choice (samples.{u} (w i) 0)
  have miss (i : I) : ¬ Reaches (s i).X.carrier δ := by
    have lt : (w i).ξ < δ := lim.succ_lt (lt_min_iff.mp i.property).1
    have record : Records (w i).ξ (s i).label (.inr 0) := ⟨(s i).grade,(s i).generic⟩
    exact fun h => record.terminal (s i).recv (h.below (Order.succ_le_of_lt lt))
  let f (i : I) : {p : LimitSegments.{u} δ // #(Extensions p) = 1} :=
    ⟨⟦(s i).X⟧,(fibre_count_mk lim (s i).X).trans (ite_eq_right (miss i))⟩
  have bound := samples_le w mono s f fun i j eq =>
    ((initial_iff lim (s i).X (s j).X).mp (Quotient.exact (congrArg Subtype.val eq))).resolve_right
      (fun h => miss i h.1)
  simpa only [card_monotone.map_min,card_omega,Cardinal.lift_min,Cardinal.lift_aleph,
    Ordinal.lift_ofNat] using bound

/-- Exact number of segments at every nonzero limit, including ω and ω₂. -/
theorem count (lim : Order.IsSuccLimit δ) :
    #(LimitSegments.{u} δ) = min (Cardinal.lift.{u+1} δ.card) (ℵ_ 2) :=
  le_antisymm (count_le lim) ((singleton_fibres_count.{u} lim).ge.trans (mk_subtype_le _))

end LimitSegments
end VCSimpler.Scott
