module

public import VCSimpler.RequestChain
public import VCSimpler.NamedCharts

/-! # The relational model on the union of a growing chain -/

@[expose] public section

namespace VCSimpler.Generic.Chain

open Coding FirstOrder FirstOrder.Language

variable {ξ : Ordinal.{0}} (T : Chain ξ)

def stageChart (i : ℕ) := (T.node i).chart

@[instance_reducible] def structureOn : chartLanguage.Structure ℕ where
  funMap f := isEmptyElim f
  RelMap {n} a xs := ∃ i, ∃ f : Fin n → Fin (T.node i).size,
    BaseChart.Fits a (T.stageChart i).base f ∧ ∀ j, (f j).val = xs j

include T

theorem names_at (i : ℕ) {n} (a : BaseChart n) (f : Fin n → Fin (T.node i).size) :
    @Names ℕ T.structureOn n a (fun x => (f x).val) ↔ a.Fits (T.stageChart i).base f := by
  refine ⟨?_,fun h => ⟨i,f,h,fun _ => rfl⟩⟩
  rintro ⟨j,g,hg,he⟩
  let u := max i j
  have li := T.inclusion i u (le_max_left ..)
  have lj := T.inclusion j u (le_max_right ..)
  have equal : Fin.castLE li.le_size ∘ f = Fin.castLE lj.le_size ∘ g :=
    funext (fun x => Fin.ext (he x).symm)
  apply (li.embeds.fits.comp_iff f).mp
  change a.Fits (T.node u).chart.base (Fin.castLE li.le_size ∘ f)
  rw [equal]; exact (lj.embeds.fits.comp_iff g).mpr hg

noncomputable def label (x : ℕ) : Stamp :=
  (T.stageChart (x+1)).label ⟨x,(Nat.lt_succ_self x).trans_le (T.grows _)⟩

theorem label_at (i : ℕ) (x : Fin (T.node i).size) : T.label x.val = (T.stageChart i).label x := by
  let u := max (x.val+1) i
  have l := T.inclusion (x.val+1) u (le_max_left ..)
  have r := T.inclusion i u (le_max_right ..)
  exact (l.embeds.label ⟨x.val,(Nat.lt_succ_self _).trans_le (T.grows _)⟩).trans (r.embeds.label x).symm

theorem visible (x : ℕ) : (T.label x).project ξ = T.label x := (T.stageChart _).visible _

theorem chart_diagram (i : ℕ) :
    @ExactDiagram ℕ T.structureOn _ (T.stageChart i).base Fin.val :=
  ⟨Fin.val_injective, fun _ a f => T.names_at i a f⟩

omit T in
/-- Put any finite injective tuple at the front of an enumeration of an
entire chain node. -/
theorem enumerate_node {n m : ℕ} (f : Fin n ↪ Fin m) :
    ∃ k, ∃ e : Fin (n+k) ≃ Fin m, ∀ i, e (Fin.castAdd k i) = f i := by
  classical
  let P (x : Fin m) := x ∈ Set.range f
  let k := Fintype.card {x // ¬ P x}
  let e₁ : Fin n ≃ {x // P x} := Equiv.ofInjective f f.injective
  let e₂ : Fin k ≃ {x // ¬ P x} := (Fintype.equivFin _).symm
  exact ⟨k,finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl P)),
    fun i => by simp [e₁,P]⟩

theorem covers : @SentenceInf.Realize chartLanguage ℕ Coding.covers ℕ T.structureOn := by
  let := T.structureOn
  apply realize_covers.mpr
  intro n xs inj
  let i := Finset.univ.sup xs + 1
  have bound (z : Fin n) : xs z < (T.node i).size :=
    ((Finset.le_sup (f := xs) (Finset.mem_univ z)).trans_lt (Nat.lt_succ_self _)).trans_le (T.grows i)
  let f : Fin n ↪ Fin (T.node i).size := ⟨fun z => ⟨xs z,bound z⟩,fun _ _ eq => inj (congrArg Fin.val eq)⟩
  obtain ⟨k,e,he⟩ := enumerate_node f
  let D := (T.stageChart i).reindex e
  let ys (j : Fin k) := (e (Fin.natAdd n j)).val
  have eq : Fin.append xs ys = Fin.val ∘ e := by
    funext z
    induction z using Fin.addCases with
    | left z => simp only [Fin.append_left,Function.comp_apply,he]; rfl
    | right z => simp [ys]
  refine ⟨k,D.base,ys,eq ▸ ?_⟩
  exact ⟨Fin.val_injective.comp e.injective,fun _ a g =>
    (T.names_at i a (e ∘ g)).trans (((T.stageChart i).reindex_embeds e).fits.comp_iff g)⟩

end VCSimpler.Generic.Chain
