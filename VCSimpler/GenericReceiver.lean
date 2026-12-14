module

public import VCSimpler.ChainModel
public import VCSimpler.NamedRestriction
public import VCSimpler.ModelHeight

/-! # Countable receivers at every countable stage, giving cofinal heights -/

@[expose] public section

namespace VCSimpler.Generic.Chain

open Coding FirstOrder FirstOrder.Language Reading
variable {ξ : Ordinal.{0}} {onlyMin : Prop} (T : Chain ξ onlyMin)

theorem lawful : @Lawful ℕ T.structureOn ξ T.label := by
  let := T.structureOn
  refine ⟨inferInstance,T.covers,T.visible,?_⟩
  intro n a xs names β hb
  obtain ⟨j,f,hf,he⟩ := names
  have src : a.Fits (T.stageChart j).base f := hf
  have eq : T.label ∘ xs = src.subchart.label := funext fun x =>
    (congrArg T.label (he x).symm).trans (T.label_at j (f x))
  rw [eq,← src.subchart_tables]
  simpa only [Function.comp_apply, ← eq] using src.subchart.blocks β hb

theorem realizes {n : ℕ} {A : Chart (Fin n) ξ} {D : Chart (Fin (n+1)) ξ}
    (hd : A.Embeds D (Fin.castAddEmb 1)) {xs : Fin n → ℕ}
    (o : @Occurs ℕ T.structureOn ξ T.label n A xs)
    (min : onlyMin → D.Fixed (Fin.castAddEmb 1)) :
    ∃ ys : Fin 1 → ℕ, @Occurs ℕ T.structureOn ξ T.label _ D (Fin.append xs ys) := by
  obtain ⟨j,f,hf,he⟩ := o.1
  let q : Request ξ := ⟨n,D,xs⟩
  have ready : q.Ready (T.node j) :=
    ⟨A,⟨f,hf.1⟩,hf.embeds_of_labels (fun i => (o.2 i).symm.trans
      ((congrArg T.label (he i)).symm.trans (T.label_at j (f i)))),hd,he⟩
  obtain ⟨z,g,hg,root⟩ := T.receives j q ready min
  let ys (i : Fin 1) := (g (Fin.natAdd n i)).val
  have tuple : Fin.append xs ys = fun i => (g i).val :=
    (congrArg (Fin.append · ys) (funext root).symm).trans
      (Fin.append_castAdd_natAdd (m := n) (n := 1) (f := Fin.val ∘ g))
  exact ⟨ys,tuple ▸ (T.names_at z D.base g).mpr hg.fits,fun i => by
    rw [tuple]; exact (T.label_at z (g i)).trans (hg.label i).symm⟩

theorem receiver : @Receiver ℕ T.structureOn ξ T.label := by
  let := T.structureOn
  exact ⟨T.lawful, receives_of_one T.lawful fun _ _ _ h min _ _ o => T.realizes h o (fun _ => min trivial)⟩

end VCSimpler.Generic.Chain

namespace VCSimpler.Reading

open Ordinal FirstOrder FirstOrder.Language TauCeti TauCeti.RelationalConfiguration

theorem height_cofinal (ξ : Ordinal.{0}) (hξ : ξ < ω₁) : ∃ q : BaseType, ξ ≤ height q := by
  obtain ⟨T⟩ := Generic.nonempty_chain ξ hξ
  let := T.structureOn
  let c := RelationalConfiguration.ofStructure chartLanguage ℕ
  have same : c.toStructure = T.structureOn := toStructure_ofStructure T.structureOn
  have reach : @Reaches ℕ c.toStructure ξ := same ▸ ⟨_,T.receiver⟩
  let := c.toStructure
  obtain ⟨v,hv⟩ := Reaches.below reach (show 0 ≤ ξ from bot_le)
  have zero (x : ℕ) : v x = none := (hv.1.visible x).symm.trans (by
    rcases v x with _ | ⟨β,n⟩ <;> simp [Stamp.project])
  have model : c ∈ modelsOf Coding.sentence :=
    mem_modelsOf.mpr (@receiver_zero_iff ℕ c.toStructure |>.mp (funext zero ▸ hv))
  exact ⟨⟦⟨c,model⟩⟧,(atStage_iff ⟨c,model⟩ ξ).mp reach⟩

end VCSimpler.Reading
