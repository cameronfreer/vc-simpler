module

public import VCSimpler.FO.LabelReadMono
public import VCSimpler.FO.LabelReadGraph
public import VCSimpler.FO.ReadRound
public import VCSimpler.FO.ReadNode

/-! # Reading all deletion labels from a tuple in the graph -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LabelRead

open FirstOrder Finset Ordinal TauCeti Survival Unsigned.System Unsigned.System.BlockMatch
open TriangleGraph.Wide
open TriangleGraph.CutLift (Center)
open scoped Classical TriangleGraph

variable {V : Type} {G : SimpleGraph V}

noncomputable local instance decoded (G : SimpleGraph V) : lang.Structure (Center G) :=
  TriangleGraph.T2.decode lang G

noncomputable local instance (priority := high) centerDec (G : SimpleGraph V) :
    DecidableEq (Center G) := Classical.typeDecidableEq _

variable {A : Laws (Center G)} {p : ℕ → Center G}
  {c : A.order.Cofinal} {hp : MarkedPath p}
  {i j n : ℕ} {a b : Fin n → Center G} {F H : Finset (Run p)}
  {ξ α : Ordinal.{0}}

/-- Agreement of graph vertices, with the initial depth included. -/
def Depth (ξ : Ordinal.{0}) (a b : Fin n → Center G) : Prop :=
  letI := HubFormulas.model G
  BFEquiv (L := HubFormulas.lang) (ω + 1 + ξ) n
    (Subtype.val ∘ a) (Subtype.val ∘ b)

theorem Depth.symm (h : Depth ξ a b) : Depth ξ b a := by
  let := HubFormulas.model G
  exact BFEquiv.symm h

theorem Depth.mono {δ : Ordinal.{0}} (h : Depth ξ a b) (le : δ ≤ ξ) : Depth δ a b := by
  let := HubFormulas.model G
  exact BFEquiv.mono h (add_le_add le_rfl le)

theorem Depth.move (h : Depth (ξ+1) a b) (x : Center G) :
    ∃ y : Center G, Depth ξ (Fin.snoc a x) (Fin.snoc b y) := by
  unfold Depth at *
  simp only [add_assoc] at h ⊢
  exact exists_center_of_graph_bf (δ := 1 + ξ) (by rw [add_assoc]; exact h) x

/-- Keep track of both actual roots, including when either one is empty. -/
def Reads (c : A.order.Cofinal) (hp : MarkedPath p) (ξ : Ordinal.{0}) : Prop :=
  ∀ {n} {a b : Fin n → Center G}, Depth ξ a b → ∀ {i} {F H : Finset (Run p)}
    (s : Suitable A p i a F) (t : Suitable A p i b H),
    ∃ d, Allowed p p i a b d ∧ d.leftBlock = s.endBlock c hp ∧
      d.flip.leftBlock = t.endBlock c hp ∧ Before ξ d

theorem Reads.tests (ih : Reads (A := A) c hp ξ) (h : Depth (ξ+1) a b)
    (s : Suitable A p i a F) (t : Suitable A p i b H) (ne : F.Nonempty) :
    Tests ξ (s.endBlock c hp) (t.endBlock c hp) (Allowed p p i a b) := by
  intro D _
  obtain ⟨x,_,hx⟩ := s.one_node hp ne D.val
  obtain ⟨y,hy⟩ := h.move x
  obtain ⟨U,_,k,hk⟩ := eventually_suitable (A := A) c hp (Fin.snoc a x)
  obtain ⟨W,_,l,hl⟩ := eventually_suitable (A := A) c hp (Fin.snoc b y)
  let m := max i (max k l)
  have u := hk m (by omega)
  have v := hl m (by omega)
  obtain ⟨q,allowed,lq,_,prior⟩ := ih hy u v
  obtain ⟨d,ok,src,tgt,sub⟩ := allowed.restrict_snoc s t (by omega)
  exact ⟨d,q,ok,src,tgt,sub,lq.symm ▸ (show D ≤ u.endBlock c hp from hx u),prior⟩

theorem Reads.row (ih : Reads (A := A) c hp ξ) (h : Depth (ξ+1) a b)
    (s : Suitable A p i a F) (t : Suitable A p i b H) :
    let S := system (l := A) c hp
    ∃ d : BlockMatch S S, Allowed p p i a b d ∧ d.leftBlock = s.endBlock c hp ∧
      d.flip.leftBlock = t.endBlock c hp ∧ Before ξ d ∧
      ∀ k, d.left k ∈ S.remaining ξ →
        S.b (S.remaining ξ) (d.left k) = S.b (S.remaining ξ) (d.right k) := by
  obtain ⟨d,ok,l,r,prior⟩ := ih (h.mono (lt_add_one ξ).le) s t
  by_cases pos : Nonempty (Fin d.size)
  · obtain ⟨k⟩ := pos
    have ne : F.Nonempty := by
      have hx : d.left k ∈ d.leftBlock.val := mem_map.mpr ⟨k,mem_univ _,rfl⟩
      rw [l] at hx
      exact (image_nonempty.mp ⟨_,hx⟩)
    have ne' : H.Nonempty := by
      have hx : d.right k ∈ d.flip.leftBlock.val := mem_map.mpr ⟨k,mem_univ _,rfl⟩
      rw [r] at hx
      exact (image_nonempty.mp ⟨_,hx⟩)
    apply (Reads.tests ih h s t ne).read
    intro D hd
    obtain ⟨u,v,o,rest⟩ := Reads.tests ih h.symm t s ne' D hd
    exact ⟨u,v,o.flip,rest⟩
  exact ⟨d,ok,l,r,prior,fun k => (pos ⟨k⟩).elim⟩

theorem read_labels (height : (system (l := A) c hp).IsHeight α) (le : ξ ≤ α) : Reads (A := A) c hp ξ := by
  induction ξ using Ordinal.limitRecOn with
  | zero =>
    intro n a b h i F H s t
    have base : @BFEquiv HubFormulas.lang _ V V
        (HubFormulas.model G) (HubFormulas.model G) (ω+1) n
        (Subtype.val ∘ a) (Subtype.val ∘ b) := by simpa [Depth] using h
    obtain ⟨m⟩ := graph_bf_generated_match base A A c hp hp i
    obtain ⟨d,dm,l,r⟩ := m.induce s t c c hp hp
    exact ⟨d,⟨m,dm⟩,l,r,before_zero _⟩
  | add_one ξ ih =>
    intro n a b h i F H s t
    have lt := (lt_add_one ξ).trans_le le
    obtain ⟨d,ok,l,r,prior,row⟩ := Reads.row (ih lt.le) h s t
    have high := (height.2 ξ lt).1
    exact ⟨d,ok,l,r,prior.next high high row⟩
  | limit ξ lim ih =>
    intro n a b h i F H s t
    let index := (ToType.mk (o := ξ)).symm
    let : Nonempty ξ.ToType := ⟨ToType.mk ⟨0,lim.bot_lt⟩⟩
    let P := fun β : ξ.ToType => fun m : Match p p i a b =>
      ∀ x y, m.Rel A A x y → LinearLabels.Copy.marks (system (l := A) c hp) (index β).val y =
        LinearLabels.Copy.marks (system (l := A) c hp) (index β).val x
    have mono : ∀ j k, j ≤ k → ∀ m, P k m → P j m := by
      intro j k jk m pm x y xy
      obtain ⟨d,dm,_,_⟩ := m.induce s t c c hp hp
      have agree : Before (index k).val d := fun z => pm _ _ ((dm ..).mp ⟨z,rfl,rfl⟩)
      exact (LinearLabels.Copy.restrict_marks (index.monotone jk) agree).apply ((dm ..).mpr xy)
    have each : ∀ j, ∃ m, P j m := by
      intro j
      obtain ⟨d,⟨m,dm⟩,_,_,prior⟩ := ih (index j).val (index j).property ((index j).property.le.trans le)
        (h.mono (index j).property.le) s t
      exact ⟨m,fun _ _ xy => prior.apply ((dm ..).mpr xy)⟩
    obtain ⟨m,all⟩ := Match.simultaneous (a := a) (b := b) (p := p) (q := p) (i := i) A A P mono each
    obtain ⟨d,dm,l,r⟩ := m.induce s t c c hp hp
    exact ⟨d,⟨m,dm⟩,l,r,before_limit lim fun β lt z =>
      by
        obtain ⟨j,hj⟩ := index.surjective ⟨β,lt⟩
        have pair := all j _ _ ((dm (d.left z) (d.right z)).mp ⟨z,rfl,rfl⟩)
        rwa [hj] at pair⟩

end VCSimpler.FO.Auxiliary.LabelRead
