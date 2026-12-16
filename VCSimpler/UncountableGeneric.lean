module

public import VCSimpler.UncountableTower

/-! # Grade-bounded receivers on an arbitrary copy of the first uncountable ordinal, with independent stamp order -/

@[expose] public section

namespace VCSimpler.UncountableModel

open Chart Ordinal Set

variable {w : Height} {X : Type*} {K : ℕ∞} {S : Set (Node w X K)}

open Coding Reading FirstOrder.Language

namespace Complete

variable {need : Prop} (u : Complete S need)

@[instance_reducible] def structureOn (_ : Complete S need) : chartLanguage.Structure X where
  funMap f := isEmptyElim f
  RelMap {n} a xs := ∃ A ∈ S, ∃ f : Fin n → Fin A.n, BaseChart.Fits a A.c.base f ∧ A.pt ∘ f = xs

theorem names_at {A : Node w X K} (ha : A ∈ S) {n} (a : BaseChart n) (f : Fin n → Fin A.n) :
    @Names X u.structureOn n a (A.pt ∘ f) ↔ a.Fits A.c.base f := by
  refine ⟨?_,fun h => ⟨A,ha,f,h,rfl⟩⟩
  rintro ⟨B,hb,g,hg,eq⟩
  obtain ⟨C,_,⟨l,hl,el⟩,⟨r,hr,er⟩⟩ := u.dir _ ha _ hb
  have same : l ∘ f = r ∘ g := funext fun i => C.pt.injective
    ((el _).trans ((congrFun eq i).symm.trans (er _).symm))
  exact (hl.fits.comp_iff f).mp (same.symm ▸ (hr.fits.comp_iff g).mpr hg)

noncomputable def label (x : X) : Stamp :=
  let b := (u.cover x).choose_spec.2
  (u.cover x).choose.c.label b.choose

theorem label_at {A : Node w X K} (ha : A ∈ S) (i : Fin A.n) :
    u.label (A.pt i) = A.c.label i := by
  let B := (u.cover (A.pt i)).choose
  have h := (u.cover (A.pt i)).choose_spec
  obtain ⟨C,_,⟨l,hl,el⟩,⟨r,hr,er⟩⟩ := u.dir _ ha B h.1
  have eq : r h.2.choose = l i := C.pt.injective
    ((er _).trans (h.2.choose_spec.trans (el i).symm))
  exact (hr.label _).trans ((congrArg C.c.label eq).trans (hl.label i).symm)

include u in
theorem finite_cover {t : Set X} (ht : t.Finite) : ∃ A ∈ S, t ⊆ range A.pt := by
  induction t, ht using Set.Finite.induction_on with
  | empty => exact ⟨_,u.nil,empty_subset _⟩
  | @insert x t _ _ ih =>
    obtain ⟨A,ha,a⟩ := ih
    obtain ⟨B,hb,b⟩ := u.cover x
    obtain ⟨C,hc,h,k⟩ := u.dir _ ha _ hb
    exact ⟨C,hc,insert_subset (Node.range_le k b) (a.trans (Node.range_le h))⟩

theorem covers : @SentenceInf.Realize _ _ Coding.covers X u.structureOn := by
  let := u.structureOn
  apply realize_covers.mpr
  intro n xs inj
  obtain ⟨A,ha,h⟩ := u.finite_cover (finite_range xs)
  choose f hf using fun i => h (mem_range_self i)
  have eq : A.pt ∘ f = xs := funext hf
  have fi : Function.Injective f := Function.Injective.of_comp (f := A.pt) (eq.symm ▸ inj)
  obtain ⟨k,e,he⟩ := enumerate_node ⟨_,fi⟩
  let ys (i : Fin k) := A.pt (e (Fin.natAdd n i))
  have tuple : Fin.append xs ys = A.pt ∘ e := by
    funext i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left,Function.comp_apply,he]; exact (hf i).symm
    | right i => rw [Fin.append_right]; rfl
  refine ⟨k,(A.c.reindex e).base,ys,tuple ▸ ?_⟩
  exact ⟨A.pt.injective.comp e.injective,fun _ a g =>
    (u.names_at ha a (e ∘ g)).trans ((A.c.reindex_embeds e).fits.comp_iff g)⟩

theorem lawful [Infinite X] : @Lawful X u.structureOn w.ξ u.label := by
  let := u.structureOn
  refine ⟨inferInstance,u.covers,?_,?_⟩
  · intro x
    obtain ⟨A,hA,i,rfl⟩ := u.cover x
    rw [u.label_at hA]
    exact A.c.visible _
  intro n a xs names β hb
  obtain ⟨A,ha,f,fit,rfl⟩ := names
  have src : a.Fits A.c.base f := fit
  have eq : u.label ∘ (A.pt ∘ f) = src.subchart.label := funext fun i => u.label_at ha (f i)
  rw [eq,← src.subchart_tables]
  simpa only [Function.comp_apply, ← eq] using src.subchart.blocks β hb

theorem inside {n} {A : Chart (Fin n) w.ξ} {xs} (h : @Occurs X u.structureOn w.ξ u.label n A xs) :
    ∃ B ∈ S, ∃ f : Fin n ↪ Fin B.n, A.Embeds B.c f ∧ B.pt ∘ f = xs := by
  obtain ⟨⟨B,hb,f,fit,rfl⟩,labels⟩ := h
  have hf : A.base.Fits B.c.base f := fit
  exact ⟨B,hb,_,hf.embeds_of_labels (fun i => (labels i).symm.trans (u.label_at hb _)),rfl⟩

theorem bound {n} {A : Chart (Fin n) w.ξ} {xs} (h : @Occurs X u.structureOn w.ξ u.label n A xs) :
    A.topGrade ≤ K := by
  obtain ⟨B,_,_,emb,_⟩ := u.inside h
  have le := emb.atGrade_le w.ξ
  rw [atGrade_self,atGrade_self] at le
  exact (ENat.natCast_le_natCast.mpr le).trans B.bound

theorem one : @OnePoint X u.structureOn w.ξ u.label need K := by
  let := u.structureOn
  intro n A D hd fixed le xs occ
  obtain ⟨B,hb,f,hf,rfl⟩ := u.inside occ
  obtain ⟨E,s⟩ := strip hf hd False
  have grade := s.grade w.ξ
  simp only [atGrade_self] at grade
  have small : E.topGrade ≤ K := by
    rw [grade]
    exact bounded_max B.bound le
  obtain ⟨G,hg,g,he,root⟩ := u.supply B hb E s.left
    (fun h => s.left_min (.inl (fixed h))) small
  let t := (donorInclusion f 1).trans g
  let ys (i : Fin 1) := G.pt (t (Fin.natAdd n i))
  have tuple : Fin.append (B.pt ∘ f) ys = G.pt ∘ t := by
    funext i
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left,Function.comp_apply,t,Function.Embedding.trans_apply,donor_left]
        using (root (f i)).symm
    | right i => rw [Fin.append_right]; rfl
  have emb : D.Embeds G.c t := s.right.comp he
  refine ⟨ys,?_⟩
  rw [tuple]
  exact ⟨(u.names_at hg D.base t).mpr emb.fits,fun i => (u.label_at hg _).trans (emb.label i).symm⟩

theorem receiver [Infinite X] : @Receiver X u.structureOn w.ξ u.label := by
  let := u.structureOn
  refine ⟨u.lawful,receives_of_one u.lawful ?_⟩
  intro n A D hd fixed _ xs occ
  have le := u.bound occ
  rw [hd.fixed_grade (fixed trivial)] at le
  exact u.one n A D hd (fun _ => fixed trivial) le xs occ

theorem generic (u : Complete S) [Infinite X] : @ExactAbove X u.structureOn w.ξ u.label ∅ (boundedClass w.ξ K) := by
  let := u.structureOn
  intro n A xs o _ k D fit labels
  exact ⟨fun ⟨_,h⟩ => u.bound h,
    fun le => u.one.finite u.lawful (fit.embeds_of_labels labels) False.elim le o⟩

end Complete
end VCSimpler.UncountableModel
