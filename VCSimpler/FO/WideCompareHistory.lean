module

public import VCSimpler.FO.WideCompareStage

/-! # Reading all earlier rows on a single matched pair of roots

At an active stage a remaining point has finite entry exactly when it
departs, and the label gives that entry. Thus the earlier rows follow
from the prior marks even when the current stage is terminal.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.WideCompare

open FirstOrder Finset Ordinal TauCeti Survival Unsigned.System Unsigned.System.BlockMatch
open TriangleGraph.Wide
open TriangleGraph.CutLift (Center)
open LabelRead (Allowed Match Suitable eventually_suitable)
open scoped Classical TriangleGraph

attribute [local instance] LabelRead.decoded LabelRead.centerDec

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {A : Laws (Center G)} {B : Laws (Center H)}
  {p : ℕ → Center G} {q : ℕ → Center H}
  {c : A.order.Cofinal} {c' : B.order.Cofinal} {hp : MarkedPath p} {hq : MarkedPath q}
  {i n : ℕ} {a : Fin n → Center G} {b : Fin n → Center H}
  {F : Finset (Run p)} {U : Finset (Run q)}
  {α γ ξ : Ordinal.{0}}

open LinearLabels.Copy

section Pairs

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
  {S : Unsigned.System X} {T : Unsigned.System Y}
  {d : BlockMatch S T} {x : X} {y : Y} {β : Ordinal.{0}}

/-- Read an individual departure from the marks, independently of the
choice of index for the pair. -/
theorem label_iff (prior : Before ξ d) (xy : d.rel x y) (lt : β < ξ) (k : ℕ+) :
    S.label x = some (β,k) ↔ T.label y = some (β,k) := by
  let j : Set.Iio ξ := ⟨β,lt⟩
  have eq : encode ξ (T.label y) = encode ξ (S.label x) := prior.apply xy
  exact (encode_eq_some_iff j k _).symm.trans
    ((iff_of_eq (congrArg (· = some (ToType.mk j,k)) eq.symm)).trans
      (encode_eq_some_iff j k _))

private theorem absent (S : Unsigned.System X) (hx : x ∉ S.remaining β) :
    S.b (S.remaining β) x = 0 := by
  apply le_bot_iff.mp
  apply iSup_le
  intro C
  exact ((S.round (S.remaining β)).outside C x (fun hx' => hx (mem_trace.mp hx').2)).le

/-- An earlier common active stage has the same row on every pair of
the match. The values outside the remaining sets are zero. -/
theorem earlier_row (hα : S.IsHeight α) (hγ : T.IsHeight γ)
    (leα : ξ ≤ α) (leγ : ξ ≤ γ) (prior : Before ξ d) (xy : d.rel x y) (lt : β < ξ) :
    S.b (S.remaining β) x = T.b (T.remaining β) y := by
  have before : Before β d := restrict_marks lt.le prior
  by_cases hx : x ∈ S.remaining β
  · have hy := (before.present xy).mp hx
    have dep (k : ℕ) : S.Departs β x k ↔ T.Departs β y k := by
      by_cases pos : 0 < k
      · exact S.label_eq_some.symm.trans
          ((label_iff prior xy lt ⟨k,pos⟩).trans T.label_eq_some)
      exact iff_of_false (fun h => pos (S.departs_positive h))
        (fun h => pos (T.departs_positive h))
    by_cases hs : S.b (S.remaining β) x = ⊤
    · rw [hs]
      symm
      by_contra ht
      obtain ⟨k,e⟩ := ENat.ne_top_iff_exists.mp ht
      have h := (dep k).mpr ⟨hy,(hγ.2 β (lt.trans_le leγ)).1,e.symm⟩
      exact (ENat.natCast_lt_top k).ne (h.2.2.symm.trans hs)
    obtain ⟨k,e⟩ := ENat.ne_top_iff_exists.mp hs
    have h := (dep k).mp ⟨hx,(hα.2 β (lt.trans_le leα)).1,e.symm⟩
    exact e.symm.trans h.2.2.symm
  exact (absent S hx).trans (absent T (mt (before.present xy).mpr hx)).symm

/-- The row at the chosen cut together with its earlier labels recovers
the full sequence of entries and presence tests through that cut. -/
theorem history (hα : S.IsHeight α) (hγ : T.IsHeight γ) (leα : ξ ≤ α) (leγ : ξ ≤ γ)
    (prior : Before ξ d) (row : ∀ k, d.left k ∈ S.remaining ξ →
      S.b (S.remaining ξ) (d.left k) = T.b (T.remaining ξ) (d.right k))
    (xy : d.rel x y) (le : β ≤ ξ) :
    (x ∈ S.remaining β ↔ y ∈ T.remaining β) ∧
    S.b (S.remaining β) x = T.b (T.remaining β) y := by
  have before : Before β d := restrict_marks le prior
  refine ⟨before.present xy,?_⟩
  rcases le.eq_or_lt with rfl|lt
  · by_cases hx : x ∈ S.remaining β
    · obtain ⟨k,rfl,rfl⟩ := xy
      exact row k hx
    exact (absent S hx).trans (absent T (mt (before.present xy).mpr hx)).symm
  exact earlier_row hα hγ leα leγ prior xy lt

end Pairs

/-- A single allowed match works for every earlier row and the current
row, and for all departure labels strictly before the cut. -/
theorem read_history (hα : (system (l := A) c hp).IsHeight α)
    (hγ : (system (l := B) c' hq).IsHeight γ) (leα : ξ ≤ α) (leγ : ξ ≤ γ)
    (h : Depth (ξ+1) a b) (s : Suitable A p i a F) (t : Suitable B q i b U) :
    let S := system (l := A) c hp
    let T := system (l := B) c' hq
    ∃ d : BlockMatch S T, Allowed p q i a b d ∧ d.leftBlock = s.endBlock c hp ∧
      d.flip.leftBlock = t.endBlock c' hq ∧ Before ξ d ∧
      ∀ x y, d.rel x y →
        (∀ β < ξ, ∀ k : ℕ+, S.label x = some (β,k) ↔ T.label y = some (β,k)) ∧
        ∀ β ≤ ξ, (x ∈ S.remaining β ↔ y ∈ T.remaining β) ∧
          S.b (S.remaining β) x = T.b (T.remaining β) y := by
  obtain ⟨d,ok,l,r,prior,row⟩ := read_rows hα hγ leα leγ h s t
  exact ⟨d,ok,l,r,prior,fun _ _ xy =>
    ⟨fun _ lt => label_iff prior xy lt,fun _ le => history hα hγ leα leγ prior row xy le⟩⟩

end VCSimpler.FO.Auxiliary.WideCompare
