module

public import VCSimpler.FO.AuxiliaryOrbitCertificatesGraph

/-! # Encoding a finite window on labeled centers -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.OrbitCertificates

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure EffectiveLegal AgeProof PrimeEffective
open EffectiveAge PrimeModel TriangleGraph TriangleGraph.CutLift Restriction
open EffectiveDiagram (Spans number read exists_table)

variable {p q : Code} {G : SimpleGraph ℕ} {test : Sample → Prop} {ι : Type}

theorem span_list {n : ℕ} (e : ι ↪ Fin n) :
    ∃ l ∈ (List.range n).sublists', Spans e l := by
  classical
  let l := (List.range n).filter fun i => decide (∃ x, number e x = i)
  refine ⟨l,List.mem_sublists'.mpr List.filter_sublist,?_⟩
  intro i
  simp only [l,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact and_iff_right_of_imp (by rintro ⟨x,rfl⟩; exact (e x).isLt)

noncomputable def onCentersIso (σ : G ≃g G) :
    letI := T2.decode lang G
    Center G ≃[lang] Center G := by
  let := T2.decode lang G
  let := HubFormulas.model G
  let s : ℕ ≃[HubFormulas.lang] ℕ := {
    toEquiv := σ.toEquiv
    map_fun' := fun {_} a => nomatch a
    map_rel' := by intro k R v; cases R; exact σ.map_rel_iff }
  exact { toEquiv := centers σ
          map_fun' := fun {_} a => isEmptyElim a
          map_rel' := by
            intro k R v
            exact StrongHomClass.realize_formula s (T2.literal R true) (v := Subtype.val ∘ v) }

theorem table_match {M : Type} [lang.Structure M] (k : ℕ)
    (σ : M ≃[lang] M) (a : ι → M) (ia : Function.Injective a) :
    (diagram k a).Matches (σ ∘ a) := by
  refine ⟨σ.injective.comp ia,fun s t => ?_⟩
  exact σ.map_rel s.val.2 (a ∘ t)

def includeSet {M : Type} {D E : Set M} (sub : D ⊆ E) : D ↪ E :=
  ⟨fun i => ⟨i.val,sub i.property⟩,fun _ _ eq => Subtype.ext (congrArg (fun x : E => x.val) eq)⟩

set_option maxHeartbeats 1200000 in
theorem encode (M : Models G) (ok : ChecksRest MapBlockLaws test)
    (init : Initial p q) (lt : p.1 < q.1) (vq : Valid q)
    {h m : ℕ} {D E : Set (Center G)} {z : ℕ → Center G} {t : Center G}
    (fin : E.Finite) (e : E ↪ Fin q.1)
    (agree : ∀ f : graph q ↪g G, ∃ σ : G ≃g G, ∀ i : E, σ i.val.val = f (e i)) :
    letI := T2.decode lang G
    ∀ w : Window h m D E z t,
    (∀ i : Fin p.1, (∃ x : D, init.emb i = e (includeSet w.sub x)) ∨
      ∃ (x : D), ∃ k, Tri (graph q) (e (includeSet w.sub x)) (init.emb i) k) →
      ∃ b, cert test p q b := by
  let := T2.decode lang G
  intro w loc
  let L := (model_iff _).mp (TriangleGraph.decode_model theory G M).1
  let _ := fin.to_subtype
  let _ := (fin.subset w.sub).to_subtype
  let j := includeSet w.sub
  obtain ⟨l,sl,sp⟩ := span_list e
  obtain ⟨d,sd,ds⟩ := span_list (j.trans e)
  have inc : ∀ i ∈ d, i ∈ l := by
    intro i hi
    obtain ⟨x,rfl⟩ := (ds _).mp hi
    exact (sp _).mpr ⟨j x,rfl⟩
  let a : E → Center G := Subtype.val
  let b : D → Center G := Subtype.val
  obtain ⟨T,ht,eq⟩ := exists_table (number e) (n := q.1) (fun x => (e x).isLt)
    (diagram (m+1) a) (h := m+1) rfl
  obtain ⟨U,hu,eu⟩ := exists_table (number (j.trans e)) (n := q.1) (fun x => (e (j x)).isLt)
    (diagram (h+1) b) (h := h+1) rfl
  let v : E := ⟨t,w.large.threshold _ le_rfl _ w.top⟩
  let u (i : ℕ) : E := if hi : i ≤ m then ⟨z i,w.path i hi⟩ else v
  have old (i) (hi : i ≤ m) : a (u i) = z i := by simp [a,u,hi]
  let y := (List.range (m+1)).map fun i => number e (u i)
  have hy (i) (hi : i ≤ m) : y.getD i 0 = number e (u i) := by
    have hy : i < y.length := by simp [y]; omega
    rw [List.getD_eq_getElem _ _ hy]
    simp [y]
  choose τ hτ using agree
  let σ := fun f => onCentersIso (τ f)
  let r := fun f => σ f ∘ a
  have val (f) (i) : (r f i).val = f (e i) := hτ f i
  refine ⟨((h,m),(d,l),(y,number e v),U,T),init,lt,vq,w.le,inc,(whole_iff init ds).mpr loc,
    (ready_iff ok L ds sd hu eu Subtype.val_injective).mpr ⟨?_,fun x => w.keep _ x.property⟩,
    (ready_iff ok L sp sl ht eq Subtype.val_injective).mpr ⟨?_,fun x => w.retained _ x.property⟩,
    (compares_iff sp ds w.le ht eq u hy v).mpr ⟨w.top,?_,fun x => w.low _ x.property,?_⟩,
    (centerBatch_iff M sp).mpr ?_,(batch_iff M ds (h+1) U (fun f => σ f ∘ b)
      (fun f i => val f (j i))).mpr ?_,(batch_iff M sp (m+1) T r val).mpr ?_,
    (markBatch_iff M (fun f => r f ∘ u) (e ∘ u) (fun i hi => (hy i hi).symm)
      (fun f i => val f (u i))).mpr ?_⟩
  · unfold b; rw [Subtype.range_val]; exact w.small
  · unfold a; rw [Subtype.range_val]; exact w.large
  · intro i hi
    rw [old _ hi,old _ hi.le]; exact w.marks.parent _ hi
  · intro x i hi nx
    rw [old _ (hi.trans w.le)]
    obtain ⟨d,hd,both⟩ := w.cut _ x.property _ hi nx
    exact ⟨⟨d,hd⟩,both⟩
  · intro f i
    rw [← val]; exact (r f i).property
  · rw [eu]; exact fun f => table_match _ _ _ Subtype.val_injective
  · rw [eq]; exact fun f => table_match _ _ _ Subtype.val_injective
  · intro f i hi
    change Marked i (σ f (a (u i)))
    rw [old _ hi]
    exact (Survival.Transport.unary (σ f) (markSymbol i) _).mpr (w.marks.marked _ hi)

end VCSimpler.FO.Auxiliary.OrbitCertificates
