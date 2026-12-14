module

public import VCSimpler.FO.AuxiliaryPrimeEffectiveWitness

/-! # The computable construction of a chain of finite graphs

Each stage first extends the current graph by a witness for its
whole tuple. A repeated schedule then processes one extension over
an earlier tuple. The witness guarantees that this search terminates.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.PrimeEffective

open EffectiveAge AgeProof

variable {G : SimpleGraph ℕ} {w : Code → Code}

private def ready (w : Code → Code) (z : Code × Code × Code) : Prop :=
  Valid z.1 ∧ Valid z.2.1 ∧ Valid z.2.2 ∧
    Initial (w z.2.1) z.1 ∧ Initial (w z.2.1) z.2.2

private theorem comp_ready (age : ComputablePred Valid) (cw : Computable w) :
    ComputablePred (ready w) := by
  have ci : ComputablePred fun p : Code × Code => Initial p.1 p.2 :=
    PrimrecPred.computablePred primrec_initial
  have u : Computable fun z : Code × Code × Code => w z.2.1 :=
    cw.comp (Computable.fst.comp .snd)
  exact (preimage age .fst).and ((preimage age (Computable.fst.comp .snd)).and
    ((preimage age (Computable.snd.comp .snd)).and
      ((preimage ci (u.pair .fst)).and (preimage ci (u.pair (Computable.snd.comp .snd))))))

private theorem re_preimage {α β : Type} [Primcodable α] [Primcodable β]
    {P : β → Prop} (h : REPred P) {f : α → β} (hf : Computable f) :
    REPred fun x => P (f x) := h.comp hf

/-- Total on all inputs. If the request is inapplicable, return the
current graph unchanged. Otherwise amalgamate over the named part. -/
theorem computable_amalgamation (m : Models G) (age : ComputablePred Valid)
    (cw : Computable w) (good : ∀ p, Valid p → Witness G p (w p)) :
    ∃ f : Code × Code × Code → Code, Computable f ∧ ∀ p b r, Valid p →
      Valid (f (p,b,r)) ∧ Initial p (f (p,b,r)) ∧
      (Valid b → Valid r → Initial (w b) p → Initial (w b) r → Over b.1 r (f (p,b,r))) := by
  let R := fun z : (Code × Code × Code) × Code =>
    (¬ ready w z.1 ∧ z.2 = z.1.1) ∨
      (Valid z.2 ∧ Initial z.1.1 z.2 ∧ Over z.1.2.1.1 z.1.2.2 z.2)
  have re : REPred R := by
    have ci : ComputablePred fun p : Code × Code => Initial p.1 p.2 :=
      PrimrecPred.computablePred primrec_initial
    apply REPred.or
    · exact ((preimage (comp_ready age cw) .fst).not.and
        (Primrec.eq.comp .snd (Primrec.fst.comp .fst)).computablePred).to_re
    · apply REPred.and
      · exact (preimage age .snd).to_re
      apply REPred.and
      · exact (preimage ci ((Computable.fst.comp .fst).pair .snd)).to_re
      let proj := fun z : (Code × Code × Code) × Code => (z.1.2.1.1,z.1.2.2,z.2)
      have cp : Computable proj :=
        (Computable.fst.comp (Computable.fst.comp (Computable.snd.comp .fst))).pair
          ((Computable.snd.comp (Computable.snd.comp .fst)).pair .snd)
      exact re_preimage (P := fun z : ℕ × Code × Code => Over z.1 z.2.1 z.2.2)
        (f := proj) re_over cp
  have total (z) : ∃ t, R (z,t) := by
    by_cases h : ready w z
    · obtain ⟨hp,hb,hr,a,c⟩ := h
      exact (amalgamate m (good _ hb) hp hr a c).imp fun _ v => .inr v
    exact ⟨z.1,.inl ⟨h,rfl⟩⟩
  obtain ⟨f,cf,hf⟩ := select re total
  refine ⟨f,cf,fun p b r hp => ?_⟩
  rcases hf (p,b,r) with ⟨no,eq⟩ | ⟨v,i,e⟩
  · change f (p,b,r) = p at eq
    rw [eq]
    exact ⟨hp,.refl _,fun hb hr a c => (no ⟨hp,hb,hr,a,c⟩).elim⟩
  · exact ⟨v,i,fun _ _ _ _ => e⟩

/-- Repeating each pair arbitrarily late lets the construction process
a request after all its named vertices and their witnesses appear. -/
def schedule (s : ℕ) : Code × Code :=
  (s.unpair.1.unpair.1.unpair,s.unpair.1.unpair.2.unpair)

theorem primrec_schedule : Primrec schedule := by
  have a := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
  exact (Primrec.unpair.comp (Primrec.fst.comp a)).pair (Primrec.unpair.comp (Primrec.snd.comp a))

theorem scheduled (b r : Code) (k : ℕ) : ∃ s ≥ k, schedule s = (b,r) :=
  ⟨Nat.pair (Nat.pair (Nat.pair b.1 b.2) (Nat.pair r.1 r.2)) k,Nat.right_le_pair _ _,
    by simp [schedule]⟩

/-- Primitive recursion on stages, with two total computable searches
as parameters. All vertex names already assigned are preserved. -/
def stages (w : Code → Code) (f : Code × Code × Code → Code) : ℕ → Code :=
  Nat.rec (0,0) fun s p => f (w p,schedule s)

/-- The recursion itself preserves primitive recursiveness. The
unbounded searches in the general construction yield computability. -/
theorem primrec_stages {f : Code × Code × Code → Code}
    (cw : Primrec w) (cf : Primrec f) : Primrec (stages w f) :=
  Primrec.nat_rec₁ (f := fun s p => f (w p,schedule s)) (0,0)
    (cf.comp ((cw.comp .snd).pair (primrec_schedule.comp .fst))).to₂

theorem computable_stages {f : Code × Code × Code → Code}
    (cw : Computable w) (cf : Computable f) : Computable (stages w f) :=
  Computable.nat_rec (h := fun (_ : ℕ) z => f (w z.2,schedule z.1)) .id (.const _)
    (cf.comp ((cw.comp (Computable.snd.comp .snd)).pair
      (primrec_schedule.to_comp.comp (Computable.fst.comp .snd)))).to₂

structure Chain (G : SimpleGraph ℕ) (w : Code → Code) (p : ℕ → Code) : Prop where
  valid : ∀ i, Valid (p i)
  witness : ∀ i, Witness G (p i) (w (p i))
  step : ∀ i, Initial (w (p i)) (p (i+1))
  extension : ∀ i r, Valid r → Initial (w (p i)) r →
    ∃ j > i, Over (p i).1 r (p j)

variable {p : ℕ → Code}

theorem Chain.mono (c : Chain G w p) {i j : ℕ} (h : i ≤ j) : Initial (p i) (p j) := by
  induction j,h using Nat.le_induction with
  | base => exact .refl _
  | succ j _ ih => exact ih.trans ((c.witness j).1.trans (c.step j))

theorem Chain.size (c : Chain G w p) (n : ℕ) : n ≤ (p n).1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact (Nat.succ_le_of_lt (ih.trans_lt (c.witness n).2.1)).trans (c.step n).1

theorem computable_chain (m : Models G) (age : ComputablePred Valid) (s : Supply G) :
    ∃ w p, Computable w ∧ Computable p ∧ Chain G w p := by
  obtain ⟨w,cw,hw⟩ := s.selector age
  obtain ⟨f,cf,hf⟩ := computable_amalgamation m age cw hw
  let p := stages w f
  have valid (i : ℕ) : Valid (p i) := by
    induction i with
    | zero =>
      change Valid (0,0)
      apply (inAge_iff m).mpr
      exact ⟨⟨Function.Embedding.ofIsEmpty,fun {x} => Fin.elim0 x⟩⟩
    | succ i ih => exact (hf _ (schedule i).1 (schedule i).2 (hw _ ih).2.2.1).1
  have wit (i) := hw _ (valid i)
  have step (i) : Initial (w (p i)) (p (i+1)) :=
    (hf _ (schedule i).1 (schedule i).2 (wit i).2.2.1).2.1
  refine ⟨w,p,cw,computable_stages cw cf,valid,wit,step,?_⟩
  intro i r vr hr
  obtain ⟨j,ij,eq⟩ := scheduled (p i) r i
  have incl : Initial (w (p i)) (w (p j)) := by
    clear eq
    induction j,ij using Nat.le_induction with
    | base => exact .refl _
    | succ k _ ih => exact ih.trans ((step k).trans (wit (k+1)).1)
  refine ⟨j+1,Nat.lt_succ_of_le ij,?_⟩
  change Over (p i).1 r (f (w (p j),schedule j))
  rw [eq]
  exact (hf _ _ _ (wit j).2.2.1).2.2 (valid i) vr incl hr

end VCSimpler.FO.Auxiliary.PrimeEffective
