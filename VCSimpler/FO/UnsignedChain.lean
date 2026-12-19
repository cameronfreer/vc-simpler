module

public import VCSimpler.FO.UnsignedAtlas
public import VCSimpler.FO.UnsignedGeneric
import VCSimpler.FO.AuxiliaryTables
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.List

/-! # A chain of finite labelled blocks meeting every extension request

The only construction hypothesis is ordinary labelled amalgamation.
A stage numbers its points by an initial segment of the naturals.
Amalgamation may identify new points, and a permutation of the amalgam
keeps the old numbering fixed.
-/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.LinearLabels

open Finset UnsignedCode
open scoped Classical

variable {J : Type} [LinearOrder J] {m n : ℕ}

/-- Ordinary amalgamation over a labelled subblock. No disjointness,
extra grade condition or control of new labels is required. -/
def Amalgamation (J : Type) [LinearOrder J] : Prop :=
  ∀ {a c d : ℕ} {A : Data (Fin a)} {C : Data (Fin c)} {D : Data (Fin d)}
    {u : Fin a → Mark J} {v : Fin c → Mark J} {w : Fin d → Mark J},
    Admissible A → Labelled A u → Admissible C → Labelled C v →
    Admissible D → Labelled D w →
    ∀ (i : UnsignedCode.Embedding A C) (j : UnsignedCode.Embedding A D),
    (∀ x, v (i x) = u x) → (∀ x, w (j x) = u x) →
    ∃ k, ∃ (F : Data (Fin k)) (z : Fin k → Mark J), Admissible F ∧ Labelled F z ∧
      ∃ (f : UnsignedCode.Embedding C F) (g : UnsignedCode.Embedding D F),
        (∀ x, z (f x) = v x) ∧ (∀ x, z (g x) = w x) ∧ ∀ x, f (i x) = g (j x)

theorem Labelled.restrict {p : Data (Fin n)} {q : Data (Fin m)} {w : Fin n → Mark J}
    (h : Labelled p w) (e : UnsignedCode.Embedding q p) :
    Labelled q (w ∘ e) := by
  intro i C hc
  have tr : (trace (start (w ∘ e) i) C).map e.toEmbedding =
      trace (start w i) (C.map e.toEmbedding) := by
    unfold trace
    rw [filter_map]
    exact congrArg (Finset.map e.toEmbedding) (filter_congr fun _ _ => Iff.rfl)
  apply e.reflect_legal
  have cut_eq (B : Finset (Fin m)) (t : ℕ) :
      (cut B (fun x => time i ((w ∘ e) x)) t).map e.toEmbedding =
        cut (B.map e.toEmbedding) (fun x => time i (w x)) t := by
    simp only [cut, Tables.threshold, filter_map, Function.comp_def]
  simp only [cut_eq,tr]
  exact h i _ ((e.part _).mp hc)

/-- A legal schedule on a closed chart passes every ambient reduction
test by intersecting the testing parts with that chart. -/
theorem lawful_on_chart {X : Type} [DecidableEq X] (s : System X) (marks : X → Mark J)
    (f : Fin n ↪ X) (closed : s.data.part (univ.map f))
    (lab : Labelled (enumerate s.data f) (marks ∘ f)) (i : J)
    (C : Finset (Fin n)) (hc : s.data.part (C.map f)) :
    Legal s.data.part s.data.grade (fun D => cut D (s.entry D))
      (trace (start marks i) (C.map f))
      (cut (trace (start marks i) (C.map f)) (fun x => time i (marks x))) := by
  have tr : (trace (start (marks ∘ f) i) C).map f = trace (start marks i) (C.map f) := by
    unfold trace
    rw [filter_map]
    exact congrArg (Finset.map f) (filter_congr fun _ _ => Iff.rfl)
  rw [← tr]
  let B := trace (start (marks ∘ f) i) C
  let r := fun x => time i ((marks ∘ f) x)
  have law : Legal (enumerate s.data f).part (enumerate s.data f).grade
      (enumerate s.data f).cuts B (cut B r) := lab i C hc
  have eq (t : ℕ) : (cut B r t).map f =
      cut (B.map f) (fun x => time i (marks x)) t := by
    simp only [cut, Tables.threshold, filter_map, Function.comp_def, r]
  have row (t : ℕ) : ((enumerate s.data f).cuts B t).map f =
      cut (B.map f) (s.entry (B.map f)) t := by
    simp only [Data.cuts, enumerate, cut, Tables.threshold, filter_map, Function.comp_def,
      entry, ENat.natCast_le_natCast]
    exact congrArg (Finset.map f) (filter_congr fun _ _ => Iff.rfl)
  change Legal _ _ _ (B.map f) _
  constructor
  · intro t ht
    rw [← eq,law.positive t ht]
  · intro t
    rw [← eq,← eq]
    exact map_subset_map.mpr (law.nested t)
  · rcases law.cap with low|high
    · left
      intro t ht
      rw [← eq,low t ht,row]
    · right
      intro t ht
      rw [← eq,high t ht]
  · rw [← eq]
    exact s.map_change closed law.start
  · intro t ht
    rw [← eq,← eq]
    exact s.map_change closed (law.step t ht)

namespace Chain

structure Stage (J : Type) [LinearOrder J] where
  size : ℕ
  data : Data (Fin size)
  marks : Fin size → Mark J
  adm : Admissible data
  legal : Labelled data marks
  perm : Equiv.Perm (Fin size)

namespace Stage

def empty (J : Type) [LinearOrder J] : Stage J :=
  ⟨0,cardinalBlock 0,fun _ => none,cardinalBlock.admissible 0,
    cardinalBlock.blank J 0,Equiv.refl _⟩

def pos (S : Stage J) : Fin S.size ↪ ℕ :=
  S.perm.toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩

theorem mem_pos (S : Stage J) (x : ℕ) : x ∈ univ.map S.pos ↔ x < S.size := by
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (S.perm i).isLt
  · intro hx
    exact mem_map.mpr ⟨S.perm.symm ⟨x,hx⟩,mem_univ _,
      congrArg Fin.val (S.perm.apply_symm_apply _)⟩

/-- A copy inside a stage, with prescribed natural numbers for its points. -/
def Has (S : Stage J) (p : Data (Fin n)) (w : Fin n → Mark J) (f : Fin n ↪ ℕ) : Prop :=
  ∃ i : UnsignedCode.Embedding p S.data,
    (∀ x, S.marks (i x) = w x) ∧ ∀ x, S.pos (i x) = f x

theorem self (S : Stage J) : S.Has S.data S.marks S.pos :=
  ⟨UnsignedCode.Embedding.refl _ S.adm.laws.whole,fun _ => rfl,fun _ => rfl⟩

instance : Preorder (Stage J) where
  le S T := T.Has S.data S.marks S.pos
  le_refl S := S.self
  le_trans := by
    rintro S T U ⟨i,h,k⟩ ⟨j,a,b⟩
    exact ⟨i.trans j,fun x => (a _).trans (h x),fun x => (b _).trans (k x)⟩

theorem mono {S T : Stage J} (h : S ≤ T) : S.size ≤ T.size := by
  obtain ⟨i,_⟩ := h
  exact i.le

theorem place (S : Stage J) {p : Data (Fin n)} {w : Fin n → Mark J}
    (hp : Admissible p) (hw : Labelled p w) (i : UnsignedCode.Embedding S.data p)
    (lab : ∀ x, w (i x) = S.marks x) :
    ∃ T : Stage J, S ≤ T ∧ T.size = n ∧ ∃ g : Fin n ↪ ℕ, T.Has p w g ∧
      ∀ x, g (i x) = S.pos x := by
  let f := S.perm.toEmbedding.trans (Fin.castLEEmb i.le)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair i f i.toEmbedding.injective f.injective
  let T : Stage J := ⟨n,p,w,hp,hw,σ⟩
  have eq (x) : T.pos (i x) = S.pos x := congrArg Fin.val (hσ x)
  exact ⟨T,⟨i,lab,eq⟩,rfl,T.pos,T.self,eq⟩

end Stage

/-- A block, its labels, a root enumeration, and the requested old positions. -/
abbrev Request (J : Type) := Σ n : ℕ, Data (Fin n) × (Fin n → Mark J) ×
  (Σ m : ℕ, (Fin m ↪ Fin n) × (Fin m ↪ ℕ))

local instance countableEmb (m : ℕ) (X : Type) [Countable X] : Countable (Fin m ↪ X) :=
  (⟨fun e => e.toFun,fun _ _ h => Function.Embedding.ext (congrFun h)⟩ :
    (Fin m ↪ X) ↪ (Fin m → X)).countable

omit [LinearOrder J] in
private theorem countable_requests [Countable J] : Countable (Request J) := by
  unfold Request Mark
  infer_instance

def Ready (S : Stage J) : Request J → Prop
  | ⟨_,p,w,_,u,f⟩ => Admissible p ∧ Labelled p w ∧ p.part (univ.map u) ∧
    S.Has (p.pullback u) (w ∘ u) f

def Done (T : Stage J) : Request J → Prop
  | ⟨_,p,w,_,u,f⟩ => ∃ g, T.Has p w g ∧ ∀ x, g (u x) = f x

theorem step (ap : Amalgamation J) (S : Stage J) (r : Request J) :
    ∃ T : Stage J, S ≤ T ∧ (Ready S r → Done T r) := by
  by_cases a : Ready S r
  · obtain ⟨n,p,w,m,u,f⟩ := r
    obtain ⟨hp,hw,hc,i,hi,pi⟩ := a
    let j := UnsignedCode.Embedding.pullback p u hc
    obtain ⟨k,F,z,hF,hz,b,c,hb,hc',eq⟩ :=
      ap (hp.of_embedding j) (hw.restrict j) S.adm S.legal hp hw i j hi (fun _ => rfl)
    obtain ⟨T,le,_,g,⟨d,hd,pd⟩,hg⟩ := S.place hF hz b hb
    refine ⟨T,le,fun _ => ⟨c.toEmbedding.trans g,
      ⟨c.trans d,fun x => (hd _).trans (hc' x),fun x => pd _⟩,?_⟩⟩
    intro x
    change g (c (j x)) = f x
    rw [← eq,hg,pi]
  · exact ⟨S,le_rfl,fun h => (a h).elim⟩


/-- Every finite request is scheduled after every specified stage. -/
structure Fair (S : ℕ → Stage J) : Prop where
  mono : Monotone S
  meet : ∀ (r : Request J) (m : ℕ), ∃ i ≥ m, Ready (S i) r → Done (S (i+1)) r

def nilEmb (n : ℕ) : Fin 0 ↪ Fin n := ⟨Fin.elim0,fun x => x.elim0⟩

def nilPos : Fin 0 ↪ ℕ := ⟨Fin.elim0,fun x => x.elim0⟩

def blank (J : Type) (n : ℕ) : Request J :=
  ⟨n,cardinalBlock n,fun _ => none,0,nilEmb n,nilPos⟩

theorem build [Countable J] (ap : Amalgamation J) : ∃ S : ℕ → Stage J, Fair S := by
  let _ : Countable (Request J) := countable_requests
  let _ : Nonempty (Request J) := ⟨blank J 0⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat (Request J)
  let r (i : ℕ) := f (Nat.unpair i).1
  choose next grow hit using fun i S => step ap S (r i)
  let S : ℕ → Stage J := Nat.rec (Stage.empty J) next
  refine ⟨S,monotone_nat_of_le_succ (fun i => grow i (S i)),?_⟩
  intro q m
  obtain ⟨j,hj⟩ := hf q
  have eq : r (Nat.pair j m) = q := by simp [r,hj]
  refine ⟨Nat.pair j m,Nat.right_le_pair _ _,?_⟩
  rw [← eq]
  exact hit _ (S _)

theorem sample_ready (S : Stage J) {w : Fin n → Mark J} (lab : Labelled (cardinalBlock n) w) :
    Ready S ⟨n,cardinalBlock n,w,0,nilEmb n,nilPos⟩ := by
  have em (B : Finset (Fin 0)) : B = ∅ := eq_empty_iff_forall_notMem.mpr fun x => x.elim0
  refine ⟨cardinalBlock.admissible n,lab,?_,
    ⟨nilEmb S.size,?_,?_,?_,fun _ x => x.elim0⟩,fun x => x.elim0,fun x => x.elim0⟩
  · rw [em univ,map_empty]
    exact (cardinalBlock.laws n).empty
  · rw [em univ,map_empty]
    exact S.adm.laws.empty
  · intro B
    rw [em B,map_empty]
    exact iff_of_true (by
      change (cardinalBlock n).part ((∅ : Finset (Fin 0)).map (nilEmb n))
      rw [map_empty]
      exact (cardinalBlock.laws n).empty) S.adm.laws.empty
  · intro B
    rw [em B,map_empty,S.data.empty]
    simp [Data.pullback,cardinalBlock]

theorem blank_ready (S : Stage J) (n : ℕ) : Ready S (blank J n) :=
  sample_ready S (cardinalBlock.blank J n)

variable {S : ℕ → Stage J}

theorem Fair.unbounded (h : Fair S) (n : ℕ) : ∃ i, n ≤ (S i).size := by
  obtain ⟨i,_,go⟩ := h.meet (blank J n) 0
  obtain ⟨_,⟨e,_⟩,_⟩ := go (blank_ready _ _)
  exact ⟨i+1,e.le⟩

/-- Taking the union only needs growth. An extension property may be
imposed separately or follow from the block laws in the limit. -/
structure Growing (S : ℕ → Stage J) : Prop where
  mono : Monotone S
  unbounded : ∀ n, ∃ i, n ≤ (S i).size

theorem Growing.cover (h : Growing S) (B : Finset ℕ) : ∃ i, B ⊆ univ.map (S i).pos := by
  obtain ⟨i,hi⟩ := h.unbounded (B.sup id + 1)
  exact ⟨i,fun x hx => ((S i).mem_pos x).mpr
    (lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f := id) hx)) hi)⟩

theorem Stage.Has.mono {R T : Stage J} {p : Data (Fin n)} {w : Fin n → Mark J}
    {f : Fin n ↪ ℕ} (h : R.Has p w f) (le : R ≤ T) : T.Has p w f := by
  obtain ⟨i,a,b⟩ := h
  obtain ⟨j,c,d⟩ := le
  exact ⟨i.trans j,fun x => (c _).trans (a x),fun x => (d _).trans (b x)⟩

/-- Charts are all subblocks of all stages, forgetting labels. -/
def Growing.atlas (h : Growing S) : Atlas ℕ := Atlas.ofDirected
  (fun {_} f p => ∃ i w, (S i).Has p w f)
  (by
    rintro n f p ⟨i,w,e,_⟩
    exact (S i).adm.of_embedding e)
  (by
    intro B
    obtain ⟨i,sub⟩ := h.cover B
    exact ⟨_,_,_,⟨i,_,(S i).self⟩,sub⟩)
  (by
    rintro m n e f p q ⟨i,u,hu⟩ ⟨j,v,hv⟩
    obtain ⟨a,_,ha⟩ := hu.mono (h.mono (le_max_left i j))
    obtain ⟨b,_,hb⟩ := hv.mono (h.mono (le_max_right i j))
    exact ⟨_,(S (max i j)).pos,_,a,b,Function.Embedding.ext ha,Function.Embedding.ext hb⟩)


namespace Growing

variable (h : Growing S)

include h in
theorem point (x : ℕ) : ∃ z : Mark J, ∀ i y, (S i).pos y = x → (S i).marks y = z := by
  obtain ⟨i,sub⟩ := h.cover {x}
  obtain ⟨y,_,eq⟩ := mem_map.mp (sub (mem_singleton_self x))
  refine ⟨(S i).marks y,?_⟩
  intro j w hw
  obtain ⟨f,hf,ef⟩ := h.mono (le_max_left i j)
  obtain ⟨g,hg,eg⟩ := h.mono (le_max_right i j)
  have same : g w = f y := (S (max i j)).pos.injective
    (by rw [eg,ef,hw,eq])
  rw [← hg w,same,hf]

noncomputable def marks (h : Growing S) (x : ℕ) : Mark J := (h.point x).choose

theorem label (i : ℕ) (x : Fin (S i).size) :
    h.marks ((S i).pos x) = (S i).marks x :=
  ((h.point _).choose_spec i x rfl).symm

theorem chart (i : ℕ) : h.atlas.chart (S i).pos (S i).data :=
  ⟨i,_,(S i).self⟩

theorem realizes {i : ℕ} {p : Data (Fin n)} {w : Fin n → Mark J} {f : Fin n ↪ ℕ}
    (copy : (S i).Has p w f) : Realizes h.atlas.system h.marks p w f := by
  have hc : h.atlas.chart f p := ⟨i,w,copy⟩
  refine ⟨h.atlas.closed hc,h.atlas.part_map hc,h.atlas.grade_map hc,h.atlas.row_map hc,?_⟩
  obtain ⟨u,hu,eq⟩ := copy
  intro x
  rw [← eq,h.label,hu]

theorem lawful (i : J) :
    h.atlas.system.Lawful (start h.marks i) (fun x => time i (h.marks x)) := by
  intro C hc
  obtain ⟨j,sub⟩ := h.cover C
  obtain ⟨B,_,rfl⟩ := subset_map_iff.mp sub
  apply lawful_on_chart _ _ _ (h.atlas.closed (h.chart j)) _ i B hc
  rw [h.atlas.enumerate_eq (h.chart j),
    show h.marks ∘ (S j).pos = (S j).marks from funext (h.label j)]
  exact (S j).legal

end Growing

namespace Fair

variable (h : Fair S)

theorem growing (h : Fair S) : Growing S := ⟨h.mono,h.unbounded⟩

include h in
theorem cover (B : Finset ℕ) : ∃ i, B ⊆ univ.map (S i).pos := h.growing.cover B

def atlas (h : Fair S) := h.growing.atlas

include h in
theorem point (x : ℕ) : ∃ z : Mark J, ∀ i y, (S i).pos y = x → (S i).marks y = z :=
  h.growing.point x

noncomputable def marks (h : Fair S) (x : ℕ) : Mark J := h.growing.marks x

theorem label (i : ℕ) (x : Fin (S i).size) :
    h.marks ((S i).pos x) = (S i).marks x := h.growing.label i x

theorem chart (i : ℕ) : h.atlas.chart (S i).pos (S i).data := h.growing.chart i

theorem realizes {i : ℕ} {p : Data (Fin n)} {w : Fin n → Mark J} {f : Fin n ↪ ℕ}
    (copy : (S i).Has p w f) : Realizes h.atlas.system h.marks p w f := h.growing.realizes copy

/-- Every occurrence of a finite block in the limit already occurs at
each stage containing its positions. -/
theorem reflect {i : ℕ} {p : Data (Fin n)} {w : Fin n → Mark J} {f : Fin n ↪ ℕ}
    (copy : Realizes h.atlas.system h.marks p w f)
    (sub : univ.map f ⊆ univ.map (S i).pos) : (S i).Has p w f := by
  obtain ⟨u,eu⟩ := Atlas.factor sub
  subst f
  have stage := h.realizes (S i).self
  refine ⟨⟨u,?_,?_,?_,?_⟩,?_,fun _ => rfl⟩
  · rw [stage.part,map_map]
    exact copy.closed
  · intro B
    rw [stage.part,map_map]
    exact copy.part B
  · intro B
    rw [← stage.grade,map_map]
    exact copy.grade B
  · intro B x
    rw [← stage.row,map_map]
    exact copy.row B x
  · intro x
    exact (stage.label (u x)).symm.trans (copy.label x)

theorem extend {p : Data (Fin n)} {w : Fin n → Mark J}
    (hp : Admissible p) (hw : Labelled p w) (u : Fin m ↪ Fin n)
    (hc : p.part (univ.map u)) (f : Fin m ↪ ℕ)
    (root : Realizes h.atlas.system h.marks (p.pullback u) (w ∘ u) f) :
    ∃ g : Fin n ↪ ℕ, Realizes h.atlas.system h.marks p w g ∧ ∀ x, g (u x) = f x := by
  obtain ⟨i,sub⟩ := h.cover (univ.map f)
  obtain ⟨j,le,go⟩ := h.meet ⟨n,p,w,m,u,f⟩ i
  have active := (h.reflect root sub).mono (h.mono le)
  obtain ⟨g,hg,eq⟩ := go ⟨hp,hw,hc,active⟩
  exact ⟨g,h.realizes hg,eq⟩


theorem lawful (i : J) :
    h.atlas.system.Lawful (start h.marks i) (fun x => time i (h.marks x)) := h.growing.lawful i

theorem generic : Generic h.atlas.system h.marks :=
  ⟨h.lawful,fun hp hw u hc f root => h.extend hp hw u hc f root⟩

end Fair
end Chain

/-- The countable generic labelled system U_J exists under ordinary
amalgamation, including for empty or non-well-founded label orders. -/
theorem exists_generic [Countable J] (ap : Amalgamation J) :
    ∃ (s : System ℕ) (marks : ℕ → Mark J), Generic s marks := by
  obtain ⟨S,h⟩ := Chain.build ap
  exact ⟨h.atlas.system,h.marks,h.generic⟩

end VCSimpler.FO.Unsigned.System.LinearLabels
