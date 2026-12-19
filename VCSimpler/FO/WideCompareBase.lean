module

public import VCSimpler.FO.LabelReadMono
public import VCSimpler.FO.LabelReadGraph
public import VCSimpler.FO.ReadRound
public import VCSimpler.FO.ReadNode

/-! # Comparing two marked paths through their common stages

The carriers, paths and stopping heights are independent. Reversing the
induction hypothesis gives tests on the second side. Successor labels
use activity on both sides, while the row comparison itself works at
either stopping height.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LabelRead

open FirstOrder
open TriangleGraph.CutLift (Center)
open scoped Classical TriangleGraph

variable {V : Type}

noncomputable local instance decoded (G : SimpleGraph V) : lang.Structure (Center G) :=
  TriangleGraph.T2.decode lang G

noncomputable local instance (priority := high) centerDec (G : SimpleGraph V) :
    DecidableEq (Center G) := Classical.typeDecidableEq _

end VCSimpler.FO.Auxiliary.LabelRead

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

/-- Back-and-forth in the original graphs, on their tuples of centers. -/
def Depth (ξ : Ordinal.{0}) (a : Fin n → Center G) (b : Fin n → Center H) : Prop :=
  @BFEquiv HubFormulas.lang _ V W (HubFormulas.model G) (HubFormulas.model H)
    (ω + 1 + ξ) n (Subtype.val ∘ a) (Subtype.val ∘ b)

theorem Depth.symm (h : Depth ξ a b) : Depth ξ b a := by
  let := HubFormulas.model G
  let := HubFormulas.model H
  exact BFEquiv.symm h

theorem Depth.mono {δ : Ordinal.{0}} (h : Depth ξ a b) (le : δ ≤ ξ) : Depth δ a b := by
  let := HubFormulas.model G
  let := HubFormulas.model H
  exact BFEquiv.mono h (add_le_add le_rfl le)

theorem Depth.move (h : Depth (ξ+1) a b) (x : Center G) :
    ∃ y : Center H, Depth ξ (Fin.snoc a x) (Fin.snoc b y) := by
  unfold Depth at *
  simp only [add_assoc] at h ⊢
  exact exists_center_of_graph_bf (δ := 1 + ξ) (by rw [add_assoc]; exact h) x

/-- A single pair relation matches the two specified roots and all labels
strictly before the given stage, including absence of a prior label. -/
def Reads (c : A.order.Cofinal) (c' : B.order.Cofinal)
    (hp : MarkedPath p) (hq : MarkedPath q) (ξ : Ordinal.{0}) : Prop :=
  ∀ ⦃n⦄ {a : Fin n → Center G} {b : Fin n → Center H}, Depth ξ a b →
    ∀ {i} {F : Finset (Run p)} {U : Finset (Run q)}
      (s : Suitable A p i a F) (t : Suitable B q i b U),
      ∃ d, Allowed p q i a b d ∧ d.leftBlock = s.endBlock c hp ∧
        d.flip.leftBlock = t.endBlock c' hq ∧ Before ξ d

theorem Reads.symm (ih : Reads (A := A) (B := B) c c' hp hq ξ) :
    Reads (A := B) (B := A) c' c hq hp ξ := by
  intro n b a h i U F t s
  obtain ⟨d,ok,l,r,prior⟩ := ih h.symm s t
  exact ⟨d.flip,ok.flip,r,l,fun k => (prior k).symm⟩

theorem Reads.tests (ih : Reads (A := A) (B := B) c c' hp hq ξ)
    (h : Depth (ξ+1) a b) (s : Suitable A p i a F) (t : Suitable B q i b U)
    (ne : F.Nonempty) :
    Tests ξ (s.endBlock c hp) (t.endBlock c' hq) (Allowed p q i a b) := by
  intro D _
  obtain ⟨x,_,hx⟩ := s.one_node hp ne D.val
  obtain ⟨y,hy⟩ := h.move x
  obtain ⟨F',_,k,hk⟩ := eventually_suitable (A := A) c hp (Fin.snoc a x)
  obtain ⟨U',_,l,hl⟩ := eventually_suitable (A := B) c' hq (Fin.snoc b y)
  let j := max i (max k l)
  have u := hk j (by omega)
  have v := hl j (by omega)
  obtain ⟨e,ok,left,_,prior⟩ := ih hy u v
  obtain ⟨d,allow,src,tgt,sub⟩ := ok.restrict_snoc s t (by omega)
  exact ⟨d,e,allow,src,tgt,sub,left.symm ▸ (show D ≤ u.endBlock c hp from hx u),prior⟩

/-- One extra move reads the current row even if only one side has stopped. -/
theorem Reads.row (ih : Reads (A := A) (B := B) c c' hp hq ξ) (h : Depth (ξ+1) a b)
    (s : Suitable A p i a F) (t : Suitable B q i b U) :
    let S := system (l := A) c hp
    let T := system (l := B) c' hq
    ∃ d : BlockMatch S T, Allowed p q i a b d ∧ d.leftBlock = s.endBlock c hp ∧
      d.flip.leftBlock = t.endBlock c' hq ∧ Before ξ d ∧
      ∀ k, d.left k ∈ S.remaining ξ →
        S.b (S.remaining ξ) (d.left k) = T.b (T.remaining ξ) (d.right k) := by
  obtain ⟨d,ok,l,r,prior⟩ := ih (h.mono (lt_add_one ξ).le) s t
  by_cases pos : Nonempty (Fin d.size)
  · obtain ⟨k⟩ := pos
    have ne : F.Nonempty := by
      have hx : d.left k ∈ d.leftBlock.val := mem_map.mpr ⟨k,mem_univ _,rfl⟩
      rw [l] at hx
      exact image_nonempty.mp ⟨_,hx⟩
    have ne' : U.Nonempty := by
      have hx : d.right k ∈ d.flip.leftBlock.val := mem_map.mpr ⟨k,mem_univ _,rfl⟩
      rw [r] at hx
      exact image_nonempty.mp ⟨_,hx⟩
    apply (ih.tests h s t ne).read
    intro D hd
    obtain ⟨u,v,o,rest⟩ := ih.symm.tests h.symm t s ne' D hd
    exact ⟨u,v,o.flip,rest⟩
  exact ⟨d,ok,l,r,prior,fun k => (pos ⟨k⟩).elim⟩

/-- The finite set of pointed matches is independent of the earlier stage.
A single match therefore realizes all earlier label constraints at a limit. -/
private theorem reads_limit (lim : Order.IsSuccLimit ξ)
    (ih : ∀ β < ξ, Reads (A := A) (B := B) c c' hp hq β) :
    Reads (A := A) (B := B) c c' hp hq ξ := by
  intro n a b h i F U s t
  let index := (ToType.mk (o := ξ)).symm
  let : Nonempty ξ.ToType := ⟨ToType.mk ⟨0,lim.bot_lt⟩⟩
  let P := fun β : ξ.ToType => fun m : Match p q i a b =>
    ∀ x y, m.Rel A B x y →
      LinearLabels.Copy.marks (system (l := B) c' hq) (index β).val y =
      LinearLabels.Copy.marks (system (l := A) c hp) (index β).val x
  have mono : ∀ j k, j ≤ k → ∀ m, P k m → P j m := by
    intro j k jk m pm x y xy
    obtain ⟨d,dm,_,_⟩ := m.induce s t c c' hp hq
    have agree : Before (index k).val d := fun z => pm _ _ ((dm ..).mp ⟨z,rfl,rfl⟩)
    exact (LinearLabels.Copy.restrict_marks (index.monotone jk) agree).apply ((dm ..).mpr xy)
  have each : ∀ j, ∃ m, P j m := by
    intro j
    obtain ⟨d,⟨m,dm⟩,_,_,prior⟩ := ih _ (index j).property (h.mono (index j).property.le) s t
    exact ⟨m,fun _ _ xy => prior.apply ((dm ..).mpr xy)⟩
  obtain ⟨m,all⟩ := Match.simultaneous A B P mono each
  obtain ⟨d,dm,l,r⟩ := m.induce s t c c' hp hq
  refine ⟨d,⟨m,dm⟩,l,r,before_limit lim ?_⟩
  intro β lt z
  obtain ⟨j,hj⟩ := index.surjective ⟨β,lt⟩
  have pair := all j _ _ ((dm (d.left z) (d.right z)).mp ⟨z,rfl,rfl⟩)
  rwa [hj] at pair

/-- Labels can be read up to and including the smaller stopping height. -/
theorem read_labels (hα : (system (l := A) c hp).IsHeight α)
    (hγ : (system (l := B) c' hq).IsHeight γ) (leα : ξ ≤ α) (leγ : ξ ≤ γ) :
    Reads (A := A) (B := B) c c' hp hq ξ := by
  induction ξ using Ordinal.limitRecOn with
  | zero =>
    intro n a b h i F U s t
    have base : @BFEquiv HubFormulas.lang _ V W
        (HubFormulas.model G) (HubFormulas.model H) (ω+1) n
        (Subtype.val ∘ a) (Subtype.val ∘ b) := by simpa [Depth] using h
    obtain ⟨m⟩ := graph_bf_generated_match base A B c' hp hq i
    obtain ⟨d,ok,l,r⟩ := m.exists_allowed s t c c' hp hq
    exact ⟨d,ok,l,r,before_zero _⟩
  | add_one ξ ih =>
    intro n a b h i F U s t
    have left := (lt_add_one ξ).trans_le leα
    have right := (lt_add_one ξ).trans_le leγ
    obtain ⟨d,ok,l,r,prior,row⟩ := (ih left.le right.le).row h s t
    exact ⟨d,ok,l,r,prior.next (hα.2 ξ left).1 (hγ.2 ξ right).1 row⟩
  | limit ξ lim ih =>
    exact reads_limit lim fun β lt => ih β lt (lt.le.trans leα) (lt.le.trans leγ)

end VCSimpler.FO.Auxiliary.WideCompare
