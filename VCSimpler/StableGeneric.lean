module

public import VCSimpler.ScottClasses

/-! # At the limit, a matched cover can be cut down to a common visible part -/

@[expose] public section

namespace VCSimpler.Reading

open TauCeti Ordinal Cardinal Set Coding Chart Context

variable {M : Type*} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

theorem Context.inter_closed (law : Lawful ξ l) (C D : Context ξ l) :
    C.chart.tables.closed (indices C.point (range D.point)) := by
  let := directed law
  obtain ⟨E,c,d⟩ := exists_ge_ge C D
  apply ((chart_fits law c).2.1 _).mpr
  have eq : (indices C.point (range D.point)).image (inclusion c) =
      Finset.univ.image (inclusion c) ∩ indices E.point (range D.point) := by
    ext i
    simp only [Finset.mem_image,mem_indices,Finset.mem_inter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,rfl⟩,by rwa [point_inclusion]⟩
    · rintro ⟨⟨j,rfl⟩,hj⟩
      exact ⟨j,by rwa [point_inclusion] at hj,rfl⟩
  rw [eq,indices_inclusion law d]
  exact E.chart.tables.inter_closed ((chart_fits law c).2.1 _ |>.mp C.chart.tables.univ_closed)
    ((chart_fits law d).2.1 _ |>.mp D.chart.tables.univ_closed)

theorem match_on_part {n m} {a b : Fin n → M} {xs ys : Fin m → M}
    {f : Fin n → Fin m} {C : Chart (Fin m) ξ} (law : Lawful ξ l) (src : Occurs l C xs)
    (dst : Names C.base ys) (ha : xs ∘ f = a) (hb : ys ∘ f = b)
    {S} (cl : C.tables.closed S) (inside : ∀ i, f i ∈ S)
    (eq : ∀ i ∈ S, l (xs i) = l (ys i)) : Match l l a b := by
  let e := S.equivFin
  let t := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  let g := fun i => e ⟨f i,inside i⟩
  have closed : C.tables.closed (carrier t) := by
    unfold carrier t
    rw [← Finset.map_map]
    simpa [Finset.attach_map_val] using cl
  let E := C.restrict t closed
  have fits := (C.restrict_embeds t closed).fits
  have back : (⇑t) ∘ g = f := funext fun _ => congrArg Subtype.val (e.symm_apply_apply _)
  exact ⟨_,E.base,xs ∘ t,ys ∘ t,g,
    ((diagram_of_names law src.1).2 _ _ _).mpr fits,((diagram_of_names law dst).2 _ _ _).mpr fits,
    fun j => eq _ (e.symm j).property,by rw [Function.comp_assoc,back,ha],
    by rw [Function.comp_assoc,back,hb]⟩

/-- Only finitely many stamps on the two chosen covers have to be visible.
The transferred cover may have other, arbitrarily late stamps outside their intersection. -/
theorem match_at_limit (lim : Order.IsSuccLimit ξ) {n} {a b : Fin n → M} (u : Receiver ξ l)
    (h : BFEquiv (L := chartLanguage) ξ n a b) : Match l l a b := by
  obtain ⟨C,hc⟩ := exists_cover u.1 (Sum.elim a b)
  choose f hf using fun i => hc (mem_range_self (Sum.inl i))
  obtain ⟨α,early⟩ := Stamp.finite_visible lim (l ∘ C.point) (fun _ => u.1.visible _)
  have small := lim.add_natCast_lt α.property C.size
  obtain ⟨ys,hy,eq⟩ := extend_cover (ξ := α.val) (h.mono small.le) C.point f (funext hf)
  have named := (BFEquiv.zero.mp (hy.mono bot_le)).rel_iff C.chart.base id |>.mp C.occurs.1
  let D : Context ξ l := ⟨_,u.1.namedChart C.chart.base ys named,ys,named,fun _ => rfl⟩
  refine match_on_part u.1 C.occurs named (funext hf) eq (D.inter_closed u.1 C) ?_ ?_
  · intro i
    apply mem_indices.mpr
    change ys (f i) ∈ range C.point
    rw [show ys (f i) = b i from congrFun eq i]
    exact hc (mem_range_self (Sum.inr i))
  · intro i hi
    obtain ⟨j,hj⟩ := mem_indices.mp hi
    change C.point j = ys i at hj
    have v := receiver_project u α.property.le
    have he : (l (C.point i)).project α = (l (ys i)).project α :=
      stamps_of_depth α v v hy i
    exact (early i).symm.trans (he.trans (show (l (ys i)).project α = l (ys i) by rw [← hj]; exact early j))

theorem match_of_limit {n} {a b : Fin n → M} (u : Receiver ω₁ l)
    (h : BFEquiv (L := chartLanguage) (ω₁ : Ordinal.{0}) n a b) : Match l l a b :=
  match_at_limit (isSuccLimit_omega 1) u h

theorem Match.all_of_generic {P : RequestClass ξ} (ex : ExactAbove l ∅ P)
    (law : Lawful ξ l) {n} {a b : Fin n → M} (h : Match l l a b) (α : Ordinal.{0}) :
    BFEquiv (L := chartLanguage) α n a b := by
  obtain ⟨_,C,xs,ys,f,hx,hy,eq,rfl,rfl⟩ := h
  let D := law.namedChart C xs hx
  exact ((compare_exact_above law law ex ex D xs ys ⟨hx,fun _ => rfl⟩ ⟨hy,fun i => (eq i).symm⟩
    (empty_subset _) (empty_subset _)).2 α).comp f

theorem stable_at_limit (lim : Order.IsSuccLimit ξ) {P : RequestClass ξ}
    (u : Receiver ξ l) (ex : ExactAbove l ∅ P) :
    SelfStabilizesCompletely (L := chartLanguage) M ξ := by
  rw [selfStabilizesCompletely_def]
  intro n a b
  exact ⟨fun h => (match_at_limit lim u h).all_of_generic ex u.1 _,fun h => h.mono le_self_add⟩

theorem stable_generic {P : RequestClass (ω₁ : Ordinal.{0})}
    (u : Receiver ω₁ l) (ex : ExactAbove l ∅ P) :
    SelfStabilizesCompletely (L := chartLanguage) M (ω₁ : Ordinal.{0}) :=
  stable_at_limit (isSuccLimit_omega 1) u ex

/-- The stage test for stabilization only needs the age and the root extension property. -/
theorem stable_iff_generic (lim : Order.IsSuccLimit ξ) (u : Receiver ξ l) :
    SelfStabilizesCompletely (L := chartLanguage) M ξ ↔
      ExactAbove l ∅ (boundedClass ξ (gradeBound ξ l)) :=
  ⟨u.generic_of_stable,stable_at_limit lim u⟩

end VCSimpler.Reading

namespace VCSimpler.Scott

open TauCeti Reading Reading.Context

universe u

variable {M : Type u} [chartLanguage.Structure M] {ξ : Ordinal.{0}} {l : M → Stamp}

/-- Every earlier block splits a singleton type. -/
theorem reached_le_rank (r : Receiver ξ l) : Ordinal.lift.{u} ξ ≤ processRank M := by
  by_contra! lt
  obtain ⟨α,ha,eq⟩ := Ordinal.lt_lift_iff.mp lt
  exact successor_unstable ⟨_,receiver_project r (Order.succ_le_of_lt ha)⟩
    ((process_le _).mp eq.ge)

/-- Among models reaching a nonzero limit, precisely the generics stabilize there. -/
theorem rank_at_limit (lim : Order.IsSuccLimit ξ) (r : Receiver ξ l) :
    processRank M = Ordinal.lift.{u} ξ ↔ ExactAbove l ∅ (boundedClass ξ (gradeBound ξ l)) := by
  rw [le_antisymm_iff, and_iff_left (reached_le_rank r), process_le, stable_iff_generic lim r]

end VCSimpler.Scott
