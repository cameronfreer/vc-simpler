module

public import VCSimpler.ChainModel
public import VCSimpler.NamedRestriction
public import VCSimpler.ModelHeight

/-! # Countable receivers at every countable stage, giving cofinal heights -/

@[expose] public section

namespace VCSimpler.Generic.Chain

open Coding FirstOrder FirstOrder.Language Reading
variable {ξ : Ordinal.{0}} (T : Chain ξ)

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

theorem realizes {n : ℕ} (a : BaseChart n) (D : Chart (Fin (n+1)) ξ)
    (fits : a.Fits D.base (Fin.castAdd 1)) (xs : Fin n → ℕ) (hn : @Names ℕ T.structureOn n a xs)
    (hr : ∀ i, T.label (xs i) = D.label (Fin.castAdd 1 i)) :
    ∃ ys : Fin 1 → ℕ, @Names ℕ T.structureOn _ D.base (Fin.append xs ys) ∧
      ∀ i, T.label (Fin.append xs ys i) = D.label i := by
  obtain ⟨j,f,hf,he⟩ := hn
  have src : a.Fits (T.stageChart j).base f := hf
  let A := src.subchart
  have eq : A.base = a := Subtype.ext src.subchart_tables
  let q : Request ξ := ⟨n,D,xs⟩
  have ready : q.Ready (T.node j) := by
    refine ⟨A,⟨f,hf.1⟩,(T.stageChart j).restrict_embeds ..,?_,he⟩
    apply BaseChart.Fits.embeds_of_labels (eq ▸ fits)
    intro i
    exact (T.label_at j (f i)).symm.trans ((congrArg T.label (he i)).trans (hr i))
  obtain ⟨z,g,hg,root⟩ := T.receives j q ready
  let ys (i : Fin 1) := (g (Fin.natAdd n i)).val
  have tuple : Fin.append xs ys = fun i => (g i).val := by
    funext i
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using (root i).symm
    | right i => simp [ys]
  exact ⟨ys,tuple ▸ (T.names_at z D.base g).mpr hg.fits,fun i => by
    rw [tuple]; exact (T.label_at z (g i)).trans (hg.label i).symm⟩

theorem receiver : @Receiver ℕ T.structureOn ξ T.label :=
  by
  let := T.structureOn
  refine ⟨T.lawful, receives_of_one T.lawful ?_⟩
  intro n a D h _ _ xs hx
  exact T.realizes a.base D h.fits xs hx.1 (fun i => (hx.2 i).trans (h.label i))

end VCSimpler.Generic.Chain

namespace VCSimpler.Reading

open Ordinal FirstOrder FirstOrder.Language TauCeti TauCeti.RelationalConfiguration

theorem height_cofinal (ξ : Ordinal.{0}) (hξ : ξ < ω₁) : ∃ q : BaseType, ξ ≤ height q := by
  obtain ⟨T⟩ := Generic.nonempty_chain ξ hξ
  let := T.structureOn
  let c := RelationalConfiguration.ofStructure chartLanguage ℕ
  have same : c.toStructure = T.structureOn := toStructure_ofStructure T.structureOn
  have reach : @Reaches ℕ c.toStructure ξ := same ▸ ⟨_,T.receiver⟩
  obtain ⟨v,hv⟩ := @Reaches.below ℕ c.toStructure ξ 0 reach (show (0 : Ordinal.{0}) ≤ ξ from bot_le)
  let := c.toStructure
  have zero (x : ℕ) : v x = none := by
    have he := hv.1.visible x
    rcases eq : v x with _ | ⟨β,n⟩
    · rfl
    · simp [eq,Stamp.project] at he
  have model : c ∈ modelsOf Coding.sentence :=
    mem_modelsOf.mpr (@receiver_zero_iff ℕ c.toStructure |>.mp (funext zero ▸ hv))
  exact ⟨⟦⟨c,model⟩⟧,(atStage_iff ⟨c,model⟩ ξ).mp reach⟩

end VCSimpler.Reading
