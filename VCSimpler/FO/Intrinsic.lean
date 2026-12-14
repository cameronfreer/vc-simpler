module

public import VCSimpler.FO.Amalgam
public import VCSimpler.FO.Completion
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.EquivFin

/-! # Finishing the profile product at all projections

At size j the finite list consists of the already admitted minimal
requests of cost below j, indexed with the root first. Lists need not
be nested. The provisional whole is never used as a trigger. -/

@[expose] public section

namespace VCSimpler.FO

open Chart

attribute [-instance] VCSimpler.binaryParts
local instance : PartPolicy false := ⟨⟩

namespace Intrinsic

abbrev Block (n : ℕ) (ξ : Ordinal.{0}) := Chart (Fin n) ξ

variable {ξ : Ordinal.{0}} {n m k a j : ℕ}

noncomputable abbrev zero (c : Block n ξ) := c.project 0 (bot_le)

structure Offer (j : ℕ) where
  a : ℕ
  k : ℕ
  root : Block a 0
  copy : Block (a+k) 0
  fits : root.Embeds copy (Fin.castAddEmb k)
  minimal : copy.Fixed (Fin.castAddEmb k)
  nontrivial : 0 < k
  small : a + k < j

structure Lists where
  count : ℕ → ℕ
  offer (j : ℕ) : Fin (count j) → Offer j

/-- Everything that will be needed from the provisional configuration.
The old whole can lose its status as a part. -/
structure Keeps (c : Block n ξ) (d : Block m ξ) (l : Fin n ↪ Fin m) : Prop where
  closed (S) : S ≠ Finset.univ → (c.tables.closed S ↔ d.tables.closed (S.map l))
  thin (S T) : c.tables.Thin S T ↔ d.tables.Thin (S.map l) (T.map l)
  row (S x) : x ∈ S → c.tables.row S x = d.tables.row (S.map l) (l x)
  label (x) : c.label x = d.label (l x)
  minimal (β) : β ≤ ξ → ∀ V, d.tables.MinimalOver (startingMask d.label β) (V.map l) ↔
      c.tables.MinimalOver (startingMask c.label β) V
  grade (β) : β ≤ ξ → d.atGrade β = c.atGrade β
  entries (β) : β ≤ ξ → ∀ x ∈ startingMask c.label β,
    d.tables.row (startingMask d.label β) (l x) = c.tables.row (startingMask c.label β) x

variable {c : Block n ξ} {d : Block m ξ} {l : Fin n ↪ Fin m}

theorem map_proper (l : Fin n ↪ Fin m) {S : Finset (Fin n)} (ne : S ≠ Finset.univ) :
    S.map l ≠ Finset.univ := by
  intro eq
  apply ne
  apply Finset.Subset.antisymm (Finset.subset_univ _)
  apply (Finset.map_subset_map (f := l)).mp
  rw [eq]
  exact Finset.subset_univ _

theorem Keeps.trans {e : Block k ξ} {r : Fin m ↪ Fin k}
    (h : Keeps c d l) (g : Keeps d e r) : Keeps c e (l.trans r) where
  closed S ne := by rw [← Finset.map_map,← g.closed _ (map_proper _ ne),h.closed _ ne]
  thin S T := by rw [← Finset.map_map,← Finset.map_map,← g.thin,h.thin]
  row S x hx := by
    rw [← Finset.map_map,h.row _ _ hx,g.row _ _ (Finset.mem_map_of_mem _ hx)]
    rfl
  label x := (h.label x).trans (g.label _)
  minimal β b V := by rw [← Finset.map_map,g.minimal β b,h.minimal β b]
  grade β b := (g.grade β b).trans (h.grade β b)
  entries β b x hx := (g.entries β b _ (mem_startingMask.mpr
    (by rw [← h.label]; exact mem_startingMask.mp hx))).trans (h.entries _ b _ hx)

theorem Keeps.embeds (h : Keeps c d l) {f : Fin a ↪ Fin n} {b : Block a 0}
    (size : a < n) : b.Embeds (zero c) f ↔ b.Embeds (zero d) (f.trans l) := by
  have ne (V : Finset (Fin a)) : V.map f ≠ Finset.univ := by
    have hv := Finset.card_le_univ V
    intro e
    have := congrArg Finset.card e
    simp at hv this
    omega
  have cl (S : Finset (Fin a)) := h.closed _ (ne S)
  constructor
  · intro u
    refine ⟨fun S => ?_,fun S T => ?_,fun S x hx => ?_,fun x => ?_⟩
    · rw [← Finset.map_map]
      exact (u.closed S).trans (cl S)
    · rw [← Finset.map_map,← Finset.map_map]
      exact (u.order S T).trans (h.thin _ _)
    · rw [← Finset.map_map]
      exact (u.row S x hx).trans (h.row _ _ (Finset.mem_map_of_mem _ hx))
    · exact (u.label x).trans (congrArg (Stamp.project 0) (h.label _))
  · intro u
    refine ⟨fun S => ?_,fun S T => ?_,fun S x hx => ?_,fun x => ?_⟩
    · exact (u.closed S).trans (by rw [← Finset.map_map]; exact (cl S).symm)
    · exact (u.order S T).trans (by rw [← Finset.map_map,← Finset.map_map]; exact (h.thin _ _).symm)
    · exact (u.row S x hx).trans (by rw [← Finset.map_map]; exact (h.row _ _ (Finset.mem_map_of_mem _ hx)).symm)
    · exact (u.label x).trans (congrArg (Stamp.project 0) (h.label _)).symm

/-- Each proper part belongs to an admitted piece. The parameter good
is only tested on smaller charts in the intended recursive use. -/
def Covered (good : ∀ n, Block n 0 → Prop) (c : Block m ξ) : Prop :=
  ∀ V, c.tables.closed V → V ≠ Finset.univ →
    ∃ n < m, ∃ (b : Block n 0) (f : Fin n ↪ Fin m),
      good n b ∧ b.Embeds (zero c) f ∧ V ⊆ carrier f

structure State (ξ : Ordinal.{0}) (good : ∀ n, Block n 0 → Prop) where
  n : ℕ
  chart : Block n ξ
  ok : Covered good chart

variable {good : ∀ n, Block n 0 → Prop}

instance : Preorder (State ξ good) where
  le s t := ∃ l, Keeps s.chart t.chart l
  le_refl s := by
    refine ⟨Function.Embedding.refl _,?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> simp
  le_trans _ _ _ := by
    rintro ⟨l,h⟩ ⟨r,g⟩
    exact ⟨l.trans r,h.trans g⟩

/-- Prepare the initial (stage zero) request for a product in stage ξ. -/
theorem Offer.lift (o : Offer j) (b : Block o.a ξ)
    (matchRoot : (zero b).tables = o.root.tables) :
    ∃ e : Block (o.a+o.k) ξ, zero e = o.copy ∧ b.Embeds e (Fin.castAddEmb o.k) ∧
      ∀ β, β ≤ ξ → MinimalAt e (Fin.castAddEmb o.k) β := by
  let f := Fin.castAddEmb (n := o.a) o.k
  let s : Fin (o.a+o.k) → Stamp := Fin.append b.label (fun _ => none)
  have left (i) : s (f i) = b.label i := Fin.append_left ..
  have vis (x) : (s x).project ξ = s x := by
    induction x using Fin.addCases with
    | left i => rw [show s (Fin.castAdd o.k i) = b.label i from left i,b.visible]
    | right i => simp [s,Stamp.project]
  have cl := (o.fits.closed _).mp o.root.tables.univ_closed
  have eq : b.tables = o.copy.tables.pullback f cl := matchRoot.trans o.fits.tables_eq
  let r : RootLabel o.copy.tables (carrier f) ξ := {
    label := s, visible := vis, blocks := fun β hb => by
      rw [carrier,← Chart.start_map s f β]
      apply (o.copy.tables.lawful_pullback_iff f cl).mp
      rw [← eq,show s ∘ f = b.label from funext left]
      simpa only [Function.comp_def,left] using b.blocks β hb }
  obtain ⟨e,t,p,q,last,all⟩ := RootLabel.extend_all o.copy cl o.minimal bot_le r (fun x _ => by
    rw [← o.copy.visible x]
    have z (u : Stamp) : u.project 0 = none := by cases u <;> simp [Stamp.project]
    rw [z,z])
  refine ⟨e,Chart.ext_tables_label t (funext p),?_,?_⟩
  · have et : b.tables = o.root.tables := matchRoot
    refine ⟨fun S => ?_,fun S T => ?_,fun S x hx => ?_,fun x => ?_⟩
    · rw [t,et]; exact o.fits.closed _
    · rw [t,et]; exact o.fits.order _ _
    · rw [t,et]; exact o.fits.row _ _ hx
    · exact (left x).symm.trans (q _ (Finset.mem_map_of_mem f (Finset.mem_univ x))).symm
  · intro β hβ
    rcases hβ.lt_or_eq with lt | rfl
    · exact all _ bot_le lt
    · unfold MinimalAt
      rw [start_eq_top]
      exact last

def Occurs (o : Offer j) (c : Block n ξ) (f : Fin o.a ↪ Fin n) :=
  ∃ g : Fin (o.a + o.k) ↪ Fin n, o.copy.Embeds (zero c) g ∧ (Fin.castAddEmb o.k).trans g = f

def Missing (o : Offer j) (c : Block n ξ) (f : Fin o.a ↪ Fin n) :=
  (∃ S : Finset (Fin n), c.tables.closed S ∧ S ≠ Finset.univ ∧ S.card = j ∧ carrier f ⊆ S) ∧
    o.root.Embeds (zero c) f ∧ ¬ Occurs o c f

theorem Missing.bound {o : Offer j} {f : Fin o.a ↪ Fin n} (h : Missing o c f) : j < n := by
  obtain ⟨S,_,ne,rfl,_⟩ := h.1
  simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr ne)

theorem extend {o : Offer j} {f : Fin o.a ↪ Fin n} (h : Missing o c f) (ok : Covered good c)
    (accepted : good _ o.copy) :
    ∃ d : Block (n+o.k) ξ, Covered good d ∧ Keeps c d (Fin.castAddEmb o.k) ∧
      Occurs o d (f.trans (Fin.castAddEmb o.k)) ∧
      ∀ V, d.tables.closed V → V ≠ Finset.univ → j ≤ V.card →
        ∃ S, c.tables.closed S ∧ S ≠ Finset.univ ∧ S.map (Fin.castAddEmb o.k) = V := by
  have cl := (h.2.1.closed _).mp o.root.tables.univ_closed
  let b := c.restrict f cl
  obtain ⟨e,eq,emb,all⟩ := o.lift b h.2.1.tables_eq.symm
  let p := placement f o.k False
  have small := o.small.trans h.bound
  obtain ⟨d,right,no,cls,ord,row,lab,parts,minim,proj⟩ :=
    serve p (c.restrict_embeds f cl) emb (by simpa using small) (by simp [o.nontrivial]) all
  have R : o.copy.Embeds (zero d) p.right := by
    rw [← eq]
    exact ⟨right.closed,right.order,right.row,fun i => congrArg (Stamp.project 0) (right.label i)⟩
  have kept : Keeps c d p.left :=
    ⟨cls,ord,row,lab,minim,fun β hβ => (proj β hβ).2.1,fun β hβ => (proj β hβ).2.2⟩
  have origin (V) (hv : d.tables.closed V) (ne : V ≠ Finset.univ) :
      (∃ S, c.tables.closed S ∧ S ≠ Finset.univ ∧ S.map p.left = V) ∨
      V ⊆ carrier p.right ∧ V.card < j := by
    rcases parts V hv ne with old | new
    · obtain ⟨S,rfl⟩ := Tables.exists_map_of_subset p.left old.1
      exact .inl ⟨S,(c.piece_closed ..).mp old,by rintro rfl; exact no hv,rfl⟩
    · right
      exact ⟨new.1.1,lt_of_le_of_lt new.2 (by simpa using o.small)⟩
  refine ⟨d,?_,kept,⟨_,R,p.commute.symm⟩,fun V hv ne le =>
    (origin V hv ne).resolve_right (fun x => (not_lt_of_ge le) x.2)⟩
  intro V hv ne
  rcases origin V hv ne with ⟨S,hs,ns,rfl⟩ | new
  · obtain ⟨r,lt,B,g,goodB,embB,sub⟩ := ok S hs ns
    refine ⟨r,by omega,B,g.trans p.left,goodB,(kept.embeds lt).mp embB,?_⟩
    unfold carrier
    rw [← Finset.map_map]
    exact Finset.map_subset_map.mpr sub
  · exact ⟨_,by omega,_,_,accepted,R,new.1⟩

/-- A large trigger after the attachment must be an old trigger.
Pull its root back along the inclusion of the old addresses. -/
theorem pull {o : Offer j} {g : Fin o.a ↪ Fin m} (h : Keeps c d l) (bad : Missing o d g)
    (old : ∀ V, d.tables.closed V → V ≠ Finset.univ → j ≤ V.card →
      ∃ S, c.tables.closed S ∧ S ≠ Finset.univ ∧ S.map l = V) :
    ∃ f, Missing o c f ∧ f.trans l = g := by
  obtain ⟨V,hv,ne,card,sub⟩ := bad.1
  obtain ⟨S,hs,ns,rfl⟩ := old V hv ne card.ge
  rw [Finset.card_map] at card
  have bound : j < n := by
    rw [← card]
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr ns)
  have pre (i) : ∃ x, x ∈ S ∧ l x = g i :=
    Finset.mem_map.mp (sub (Finset.mem_map_of_mem g (Finset.mem_univ i)))
  choose u hu he using pre
  let f : Fin o.a ↪ Fin n :=
    ⟨u,fun i i' e => g.injective (by rw [← he,← he i',e])⟩
  have eq : f.trans l = g := Function.Embedding.ext he
  have sz := o.small.trans bound
  refine ⟨f,⟨⟨S,hs,ns,card,?_⟩,(h.embeds (by omega : o.a < n)).mpr (eq.symm ▸ bad.2.1),?_⟩,eq⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact hu i
  · rintro ⟨v,hv,hf⟩
    rw [← hf] at eq
    exact bad.2.2 ⟨_,(h.embeds sz).mp hv,eq⟩

namespace Lists

variable (L : Lists)

/-- Only natural number addresses are used in the queue. Appending a
copy preserves every old address literally. -/
abbrev Key := Σ j, Σ i : Fin (L.count j), Fin (L.offer j i).a → ℕ

def key (j) (i : Fin (L.count j)) (f : Fin (L.offer j i).a ↪ Fin n) : L.Key :=
  ⟨j,i,fun x => (f x).val⟩

open Classical in
noncomputable def pending (c : Block n ξ) : Finset L.Key :=
  (Finset.range n).biUnion fun j => Finset.univ.biUnion fun i : Fin (L.count j) =>
    (Finset.univ.filter (Missing (L.offer j i) c)).image (L.key j i)

theorem pending_iff {x} : x ∈ L.pending c ↔
    ∃ j i f, Missing (L.offer j i) c f ∧ L.key j i f = x := by
  classical
  simp only [pending,Finset.mem_biUnion,Finset.mem_range,Finset.mem_univ,true_and,
    Finset.mem_image,Finset.mem_filter]
  exact ⟨fun ⟨j,_,ok⟩ => ⟨j,ok⟩,fun ⟨j,i,f,h,e⟩ => ⟨j,h.bound,i,f,h,e⟩⟩

noncomputable def requests (ξ : Ordinal.{0}) (good : ∀ n, Block n 0 → Prop)
    (ok : ∀ j i, good _ (L.offer j i).copy) : Requests (State ξ good) L.Key where
  pending s := L.pending s.chart
  size x := x.1
  attach := by
    intro s x hx
    obtain ⟨j,i,f,h,rfl⟩ := L.pending_iff.mp hx
    obtain ⟨d,yes,kept,copy,origin⟩ := extend h s.ok (ok j i)
    refine ⟨⟨_,d,yes⟩,⟨_,kept⟩,?_⟩
    intro y hy le
    obtain ⟨k,p,g,bad,rfl⟩ := L.pending_iff.mp hy
    have jk : j ≤ k := le
    obtain ⟨u,missing,rfl⟩ := pull kept bad fun V hv ne large => origin V hv ne (jk.trans large)
    refine ⟨L.pending_iff.mpr ⟨k,p,u,missing,rfl⟩,?_⟩
    intro e
    have eq : L.key k p u = L.key j i f := e
    simp only [key,Sigma.mk.injEq] at eq
    obtain ⟨rfl,w⟩ := eq
    have w' := eq_of_heq w
    simp only [Sigma.mk.injEq] at w'
    obtain ⟨rfl,he⟩ := w'
    have : u = f := Function.Embedding.ext fun a => Fin.ext (congrFun (eq_of_heq he) a)
    subst u
    exact bad.2.2 copy

/-- Complete a provisional chart against the finite lists of smaller
minimal copies. All conclusions refer to the same inclusion and the
same finished chart, at once for all stages up to ξ. -/
theorem finish (ok : ∀ j i, good _ (L.offer j i).copy) (h : Covered good c) :
    ∃ m, ∃ (d : Block m ξ) (l : Fin n ↪ Fin m),
      Keeps c d l ∧ Covered good d ∧ ∀ j i f, ¬ Missing (L.offer j i) d f := by
  obtain ⟨s,⟨l,kept⟩,done⟩ := (L.requests ξ good ok).complete ⟨n,c,h⟩
  refine ⟨s.n,s.chart,l,kept,s.ok,fun j i f miss => ?_⟩
  have live : L.key j i f ∈ L.pending s.chart := L.pending_iff.mpr ⟨_,_,_,miss,rfl⟩
  change L.pending s.chart = ∅ at done
  exact Finset.notMem_empty _ (done ▸ live)

end Lists

end Intrinsic
end VCSimpler.FO
