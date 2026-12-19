module

public import VCSimpler.FO.WideCompareStage
public import TauCeti.ModelTheory.BackAndForth.AllLevels

/-! # Finite survivor requests in potentially isomorphic graphs

Represent each requested point by a single level-one vertex. Playing
these finite tuples on both sides puts all the points in the two roots of
one comparison, without matching the ambient cardinalities.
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

/-- The named level-one representatives force the requested survivors
into every suitable end containing the tuple. -/
theorem request (A : Laws (Center G)) (hp : MarkedPath p) (D : Finset (Point A p)) :
    ∃ x : Fin D.card → Center G, ∀ {n} {a : Fin n → Center G} {i} {F : Finset (Run p)},
      Set.range x ⊆ Set.range a → Suitable A p i a F → D ⊆ F.image (point A) := by
  let f := D.equivFin.symm
  let r (j : Fin D.card) : Run p := (f j).val.out
  choose x hx he using fun j => (r j).singleton A
  refine ⟨x,?_⟩
  intro n a i F sub s y hy
  obtain ⟨j,eq⟩ := f.surjective ⟨y,hy⟩
  have pt : point A (r j) = y :=
    (Quotient.out_eq (f j).val).trans (congrArg Subtype.val eq)
  have mem : ((r j).edge 0 : Set (Center G)) ⊆ LabelRead.generated p 0 a := by
    rw [he]
    intro u hu
    have e : u = x j := mem_singleton.mp hu
    obtain ⟨k,hk⟩ := sub (Set.mem_range_self j)
    rw [e,← hk]
    exact LabelRead.coord_mem _ _ _ _ (fun h => h (.vertices 0) (hk.symm ▸ hx j))
  exact (s.mem_iff y).mpr ⟨_,pt,LabelRead.follow A hp mem (Nat.zero_le i)⟩

/-- Spend a finite number of graph moves on centers. -/
theorem Depth.append {m : ℕ} (h : Depth (ξ + m) a b) (x : Fin m → Center G) :
    ∃ y : Fin m → Center H, Depth ξ (Fin.append a x) (Fin.append b y) := by
  induction m generalizing ξ with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    rw [Fin.append_right_nil a x rfl,Fin.append_right_nil b _ rfl]
    simpa using h
  | succ m ih =>
    rw [Nat.add_comm, Nat.cast_add, Nat.cast_one, ← add_assoc] at h
    obtain ⟨y,hy⟩ := ih h (Fin.init x)
    obtain ⟨z,hz⟩ := hy.move (x (Fin.last m))
    refine ⟨Fin.snoc y z,?_⟩
    rw [← Fin.snoc_init_self x,Fin.append_snoc,Fin.append_snoc]
    exact hz

/-- Prescribe finite sets on both sides at the cost of one move per
point, followed by the depth for reading the current row. -/
theorem cover_rows (hα : (system (l := A) c hp).IsHeight α)
    (hγ : (system (l := B) c' hq).IsHeight γ) (leα : ξ ≤ α) (leγ : ξ ≤ γ)
    (D : Finset (Point A p)) (E : Finset (Point B q))
    (h : Depth (ξ + 1 + E.card + D.card) a b) :
    let S := system (l := A) c hp
    let T := system (l := B) c' hq
    ∃ d : BlockMatch S T, D ⊆ d.leftBlock.val ∧ E ⊆ d.flip.leftBlock.val ∧ Before ξ d ∧
      ∀ k, d.left k ∈ S.remaining ξ →
        S.b (S.remaining ξ) (d.left k) = T.b (T.remaining ξ) (d.right k) := by
  obtain ⟨x,hx⟩ := request A hp D
  obtain ⟨y,hy⟩ := request B hq E
  obtain ⟨w,hw⟩ := h.append x
  obtain ⟨z,hz⟩ := hw.symm.append y
  obtain ⟨F,_,k,hk⟩ := eventually_suitable (A := A) c hp (Fin.append (Fin.append a x) z)
  obtain ⟨U,_,l,hl⟩ := eventually_suitable (A := B) c' hq (Fin.append (Fin.append b w) y)
  have s := hk (max k l) (le_max_left ..)
  have t := hl (max k l) (le_max_right ..)
  obtain ⟨d,_,left,right,prior,row⟩ := read_rows hα hγ leα leγ hz.symm s t
  refine ⟨d,?_,?_,prior,row⟩
  · rw [left]
    apply hx _ s
    rintro _ ⟨j,rfl⟩
    exact ⟨(Fin.natAdd n j).castAdd E.card,by simp⟩
  · rw [right]
    apply hy _ t
    rintro _ ⟨j,rfl⟩
    exact ⟨Fin.natAdd (n+D.card) j,by simp⟩

/-- A finite request on each side can be served by the same match. -/
theorem potential_rows_both
    (pot : @PotentialIso HubFormulas.lang V W (HubFormulas.model G) (HubFormulas.model H))
    (hα : (system (l := A) c hp).IsHeight α)
    (hγ : (system (l := B) c' hq).IsHeight γ) (leα : ξ ≤ α) (leγ : ξ ≤ γ)
    (D : Finset (Point A p)) (E : Finset (Point B q)) :
    let S := system (l := A) c hp
    let T := system (l := B) c' hq
    ∃ d : BlockMatch S T, D ⊆ d.leftBlock.val ∧ E ⊆ d.flip.leftBlock.val ∧ Before ξ d ∧
      ∀ k, d.left k ∈ S.remaining ξ →
        S.b (S.remaining ξ) (d.left k) = T.b (T.remaining ξ) (d.right k) := by
  let := HubFormulas.model G
  let := HubFormulas.model H
  apply cover_rows hα hγ leα leγ D E (a := Fin.elim0) (b := Fin.elim0)
  unfold Depth
  rw [Subsingleton.elim (Subtype.val ∘ (Fin.elim0 : Fin 0 → Center G)) Fin.elim0,
    Subsingleton.elim (Subtype.val ∘ (Fin.elim0 : Fin 0 → Center H)) Fin.elim0]
  exact potentialIso_iff_bfEquiv_all.mp pot _

/-- One-sided coverage in the form used to compare deletion invariants. -/
theorem potential_rows
    (pot : @PotentialIso HubFormulas.lang V W (HubFormulas.model G) (HubFormulas.model H))
    (hα : (system (l := A) c hp).IsHeight α)
    (hγ : (system (l := B) c' hq).IsHeight γ) (leα : ξ ≤ α) (leγ : ξ ≤ γ) :
    let S := system (l := A) c hp
    let T := system (l := B) c' hq
    ∀ D : Finset (Point A p), ∃ d : BlockMatch S T, D ⊆ d.leftBlock.val ∧ Before ξ d ∧
      ∀ k, d.left k ∈ S.remaining ξ →
        S.b (S.remaining ξ) (d.left k) = T.b (T.remaining ξ) (d.right k) := by
  intro S T D
  obtain ⟨d,sub,_,prior,row⟩ := potential_rows_both pot hα hγ leα leγ D ∅
  exact ⟨d,sub,prior,row⟩

end VCSimpler.FO.Auxiliary.WideCompare
