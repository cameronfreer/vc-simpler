module

public import VCSimpler.FO.AuxiliaryOrbitCertificatesChecks
public import VCSimpler.FO.AuxiliaryOrbitCertificatesBatch

/-! # Recognizing graph extensions with finite orbit certificates -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.OrbitCertificates

open FirstOrder FirstOrder.Language EffectiveLegal EffectiveSearch AgeProof PrimeEffective
open EffectiveAge PrimeModel TriangleGraph TriangleGraph.CutLift Primrec
open EffectiveDiagram (Spans number)
open scoped EffectiveSearch.Graph

abbrev Data := (ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × ℕ) ×
  EffectiveDiagram.Table × EffectiveDiagram.Table

def whole (p q : Code) (d : List ℕ) :=
  ∀ i ∈ List.range p.1, i ∈ d ∨ ∃ j ∈ d, ∃ k ∈ List.range q.1,
    edge q j i = true ∧ edge q j k = true ∧ edge q i k = true

theorem pr_whole : PrimrecPred fun x : Code × Code × List ℕ => whole x.1 x.2.1 x.2.2 := by
  unfold whole
  repeat' with_reducible first
    | apply prId
    | apply allSlots
    | apply someSlot
    | apply PrimrecPred.and
    | apply PrimrecPred.or
    | apply prMem
    | apply prEq
    | apply primrec_edge
    | apply prRange
    | apply EffectiveLegal.left
    | apply EffectiveLegal.right
    | exact Primrec.const _

def cert (test : Sample → Prop) (p q : Code) (b : Data) :=
  let ((h,m),(d,l),(z,t),U,T) := b
  Initial p q ∧ p.1 < q.1 ∧ Valid q ∧ h ≤ m ∧ (∀ i ∈ d, i ∈ l) ∧ whole p q d ∧
    ready test q.1 (h+1) d U ∧ ready test q.1 (m+1) l T ∧ compares h m d l z t T ∧
    passes q (centerBatch q l) ∧ passes q (batch q (h+1) d U) ∧
    passes q (batch q (m+1) l T) ∧ passes q (markBatch q m z)

set_option maxHeartbeats 1400000 in
theorem re_cert {test : Sample → Prop} (pt : PrimrecPred test)
    (ha : REPred (consequences graphTheory)) :
    REPred fun x : (Code × Code) × Data => cert test x.1.1 x.1.2 x.2 := by
  let X := (Code × Code) × Data
  have p : Primrec fun x : X => x.1.1 := fst.comp fst
  have q : Primrec fun x : X => x.1.2 := snd.comp fst
  have h : Primrec fun x : X => x.2.1.1 := fst.comp (fst.comp snd)
  have m : Primrec fun x : X => x.2.1.2 := snd.comp (fst.comp snd)
  have d : Primrec fun x : X => x.2.2.1.1 := fst.comp (fst.comp (snd.comp snd))
  have l : Primrec fun x : X => x.2.2.1.2 := snd.comp (fst.comp (snd.comp snd))
  have z : Primrec fun x : X => x.2.2.2.1.1 := fst.comp (fst.comp (snd.comp (snd.comp snd)))
  have t : Primrec fun x : X => x.2.2.2.1.2 := snd.comp (fst.comp (snd.comp (snd.comp snd)))
  have u : Primrec fun x : X => x.2.2.2.2.1 := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have v : Primrec fun x : X => x.2.2.2.2.2 := snd.comp (snd.comp (snd.comp (snd.comp snd)))
  have query {a : X → List ℕ} (c : Primrec a) :
      REPred fun x : X => passes x.1.2 (a x) :=
    (preimage (computable_passes ha) (q.pair c).to_comp).to_re
  have sub : PrimrecPred fun x : X => ∀ i ∈ x.2.2.1.1, i ∈ x.2.2.1.2 :=
    allSlots d (prMem snd (l.comp fst))
  have age : ComputablePred Valid := computable_of_re ha
  apply REPred.and (primrec_initial.comp p q).computablePred.to_re
  apply REPred.and (nat_lt.comp (fst.comp p) (fst.comp q)).computablePred.to_re
  apply REPred.and (preimage age q.to_comp).to_re
  apply REPred.and (nat_le.comp h m).computablePred.to_re
  apply REPred.and sub.computablePred.to_re
  apply REPred.and (pr_whole.comp (p.pair (q.pair d))).computablePred.to_re
  apply REPred.and (pr_ready pt (fst.comp q) (prSucc h) d u).computablePred.to_re
  apply REPred.and (pr_ready pt (fst.comp q) (prSucc m) l v).computablePred.to_re
  apply REPred.and (pr_compares h m d l z t v).computablePred.to_re
  apply REPred.and (query (pr_centerBatch.comp q l))
  apply REPred.and (query (pr_batch q (prSucc h) d u))
  exact (query (pr_batch q (prSucc m) l v)).and (query (pr_markBatch q m z))

variable {p q : Code} {G : SimpleGraph ℕ} {ι κ : Type} {d l : List ℕ}

theorem whole_iff (init : Initial p q) {e : κ ↪ Fin q.1} (sp : Spans e d) :
    whole p q d ↔ ∀ i : Fin p.1, (∃ x, init.emb i = e x) ∨
      ∃ x k, Tri (graph q) (e x) (init.emb i) k := by
  constructor
  · intro h i
    rcases h i (List.mem_range.mpr i.isLt) with hi | ⟨j,hj,k,hk,a,b,c⟩
    · obtain ⟨x,hx⟩ := (sp _).mp hi
      exact .inl ⟨x,Fin.ext hx.symm⟩
    obtain ⟨x,rfl⟩ := (sp _).mp hj
    exact .inr ⟨x,⟨k,List.mem_range.mp hk⟩,(edge_iff _ _ _).mp a,
      (edge_iff _ _ _).mp b,(edge_iff _ _ _).mp c⟩
  · intro h i hi
    rcases h ⟨i,List.mem_range.mp hi⟩ with ⟨x,hx⟩ | ⟨x,k,a,b,c⟩
    · exact .inl ((sp _).mpr ⟨x,congrArg Fin.val hx.symm⟩)
    exact .inr ⟨_,(sp _).mpr ⟨x,rfl⟩,k,List.mem_range.mpr k.isLt,
      (edge_iff _ _ _).mpr a,(edge_iff _ _ _).mpr b,(edge_iff _ _ _).mpr c⟩

theorem lift [Finite κ] (M : Models G) (init : Initial p q) {e : κ ↪ Fin q.1}
    (sp : Spans e d) (wh : whole p q d) (f g : graph q ↪g G)
    (a : κ → Center G) (ha : ∀ i, (a i).val = f (e i)) :
    letI := T2.decode lang G
    ∀ σ : Center G ≃[lang] Center G, (∀ i, (σ (a i)).val = g (e i)) →
      ∃ τ : G ≃g G, ∀ i, i.val < p.1 → τ (f i) = g i := by
  let := T2.decode lang G
  intro σ eq
  have loc := (whole_iff init sp).mp wh
  have ex (i) : ∃ x k, (init.emb i = e x ∧ k = e x) ∨ Tri (graph q) (e x) (init.emb i) k := by
    rcases loc i with ⟨x,h⟩ | ⟨x,k,h⟩
    · exact ⟨x,_,.inl ⟨h,rfl⟩⟩
    exact ⟨x,k,.inr h⟩
  choose x k hk using ex
  let u := Sum.elim (⇑init.emb) (Sum.elim k (⇑e))
  let j : κ → Fin p.1 ⊕ (Fin p.1 ⊕ κ) := fun i => .inr (.inr i)
  have cl : PrimeModel.Complete G (f ∘ u) j := by
    have tri {i} (b : Tri (graph q) (e (x i)) (init.emb i) (k i)) :
        Tri G (f (e (x i))) (f (init.emb i)) (f (k i)) :=
      ⟨f.map_rel_iff.mpr b.1,f.map_rel_iff.mpr b.2.1,f.map_rel_iff.mpr b.2.2⟩
    rintro (i | (i | i))
    · rcases hk i with h | t
      · exact .inl ⟨x i,congrArg f h.1⟩
      exact .inr ⟨x i,.inr (.inl i),tri t⟩
    · rcases hk i with h | t
      · exact .inl ⟨x i,congrArg f h.2⟩
      exact .inr ⟨x i,.inl i,(tri t).flip⟩
    exact .inl ⟨i,rfl⟩
  have same : SameGraph G (f ∘ u) (g ∘ u) := fun _ _ =>
    ⟨f.injective.eq_iff.trans g.injective.eq_iff.symm,f.map_rel_iff.trans g.map_rel_iff.symm⟩
  have own (i) : Owner G ((f ∘ u) (j i)) := by
    change Owner G (f (e i))
    rw [← ha i]; exact (a i).property
  have pres := (TriangleGraph.decode_model theory G M).2
  obtain ⟨r,hr⟩ := initial_tips (e := σ.toEquiv) pres.laws cl same own
    (fun i => by rw [show (⟨_,own i⟩ : Center G) = a i from Subtype.ext (ha i).symm]; exact eq i)
  have respects : Respects (onCenters Subtype.val (reports lang (Center G)))
      (onCenters Subtype.val (reports lang (Center G))) σ.toEquiv := by
    intro n _ c b h
    let v : Fin n → Center G := fun i => ⟨c i,(h i).choose⟩
    rw [show b = Subtype.val ∘ (σ ∘ v) from funext fun i => (h i).choose_spec.symm]
    change onCenters Subtype.val _ n (Subtype.val ∘ v) ↔ _
    rw [onCenters_iff Subtype.val_injective,onCenters_iff Subtype.val_injective]
    exact reports_equiv σ n v
  obtain ⟨τ,hτ⟩ := extend_tips pres.laws pres.sound pres.ext respects r
  exact ⟨τ,fun i hi => hτ _ _ (hr (.inl ⟨i,hi⟩))⟩

end VCSimpler.FO.Auxiliary.OrbitCertificates
