module

public import VCSimpler.FO.UnsignedCopyJoin
public import VCSimpler.FO.UnsignedAdmissionFinite

/-! # Isomorphisms at the stopping cut of an unsigned system -/

@[expose] public section

namespace VCSimpler.FO

namespace Unsigned.System.Terminal

open Finset UnsignedCode LinearLabels LinearLabels.Copy BlockMatch Union.Rounds
open scoped Classical ENat

variable {X Y J : Type} [DecidableEq X] [DecidableEq Y] [LinearOrder J]
  {s : System X} {t : System Y} {m : X → Mark J} {l : Y → Mark J}

/-- When all surviving root entries are infinite, any labelled request can
be placed. The high cover only has to realize the constant cap through the
requested grade. -/
theorem receive (join : Prescribed J) (ctx : Cut s m Set.univ) (eq : Equal s m Set.univ)
    (high : s.K (rem m) = ⊤) (stop : ¬ s.Active (rem m))
    {a d : ℕ} {D : Data (Fin d)} {w : Fin d → Mark J}
    (adm : Admissible D) (lab : Labelled D w) (u : Fin a ↪ Fin d)
    (cl : D.part (univ.map u)) (f : Fin a ↪ X)
    (root : Realizes s m (D.pullback u) (w ∘ u) f) :
    ∃ g : Fin d ↪ X, Realizes s m D w g ∧ ∀ x, g (u x) = f x := by
  let i := UnsignedCode.Embedding.pullback D u cl
  apply copy_cap (i := i) join ctx eq root adm lab (fun _ _ _ _ => Set.mem_univ _) high
  right
  intro x hx
  have mem : f x ∈ rem m := (root.label x).trans hx
  have top : s.b (rem m) (f x) = ⊤ := by
    by_contra ne
    exact stop ⟨high,_,mem,ne⟩
  rw [top]
  exact le_top

theorem unbounded [Infinite X] [WellFoundedLT J] (join : Prescribed J)
    (ctx : Cut s m Set.univ) (high : s.K (rem m) = ⊤) (stop : ¬ s.Active (rem m)) :
    Generic s m :=
  ⟨ctx.legal,receive join ctx (equal join ctx) high stop⟩

/-- A match attaining the bound on the source is enough for a forward move. -/
theorem boundedMove (ctx : Cut s m Set.univ) (eq : Equal t l Set.univ)
    (p : BlockMatch s t) (hp : Agrees m l p) (att : p.Attains (rem m)) (x : X) :
    ∃ q, Agrees m l q ∧ p ≤ q ∧ ∃ y, q.rel x y := by
  obtain ⟨C,hC,sub⟩ := s.cover (insert x (univ.map p.left))
  obtain ⟨f,hf⟩ := exists_enum C
  rw [← hf] at hC sub
  obtain ⟨hx,sub⟩ := insert_subset_iff.mp sub
  have orig := Realizes.of_enum s m p.left p.closed
  obtain ⟨i,hi⟩ := orig.inside sub
  let w := m ∘ f
  have labels : w ∘ i = m ∘ p.left := funext fun z => congrArg m (hi z)
  have root : Realizes t l (enumerate s.data p.left) (w ∘ i) p.right := by
    rw [labels]
    exact ⟨(p.part _).mp p.closed,p.part,p.grade,p.row,hp⟩
  let V : s.Block := ⟨_,hC⟩
  have le : p.leftBlock ≤ V := sub
  have tie : Tie i w := by
    unfold Tie
    rw [labels,grade_last orig,grade_last (Realizes.of_enum s m f hC)]
    apply le_antisymm
    · apply ENat.natCast_le_natCast.mp
      exact (le_iSup (fun U : s.Block => ((s.round (rem m)).H U : ℕ∞)) V).trans att.ge
    · exact (s.round (rem m)).mono le
  obtain ⟨g,hg,fix⟩ := eq i (s.admitted f hC) (labelled_enum ctx.legal f)
    (fun _ _ _ _ => Set.mem_univ _) root tie
  let q : BlockMatch s t := ⟨_,f,g,hC,hg.part,hg.grade,hg.row⟩
  obtain ⟨z,_,rfl⟩ := mem_map.mp hx
  refine ⟨q,hg.label,?_,g z,z,rfl,rfl⟩
  rintro _ _ ⟨a,rfl,rfl⟩
  exact ⟨i a,hi a,fix a⟩

theorem bounded [Countable X] [Countable Y] [Infinite X] [Infinite Y] [WellFoundedLT J]
    (join : Prescribed J) (left : Cut s m Set.univ) (right : Cut t l Set.univ)
    (p : BlockMatch s t) (hp : Agrees m l p) (hs : p.Attains (rem m))
    (ht : p.flip.Attains (rem l)) : Nonempty (Iso s t) := by
  have back : ∀ q : BlockMatch s t, Agrees m l q → q.Attains (rem m) →
      q.flip.Attains (rem l) → ∀ y, ∃ r, Agrees m l r ∧ q ≤ r ∧ ∃ x, r.rel x y := by
    intro q hq _ a y
    obtain ⟨r,hr,le,x,hx⟩ := boundedMove right (equal join left) q.flip
      (fun i => (hq i).symm) a y
    exact ⟨r.flip,fun i => (hr i).symm,flip_mono le,x,flip_rel.mpr hx⟩
  obtain ⟨e,_⟩ := exists_iso_of_attains hp hs ht (fun q hq a _ => boundedMove left
    (equal join right) q hq a) back
  exact ⟨e⟩

/-- A bounded code records one enumeration of an attaining block and its labels.
The unbounded stop has a single code. -/
abbrev Code (J : Type) := Option (Σ n : ℕ, Data (Fin n) × (Fin n → Mark J))

def HasCode (s : System X) (m : X → Mark J) : Code J → Prop
  | none => s.K (rem m) = ⊤
  | some ⟨_,A,v⟩ => ∃ f, Realizes s m A v f ∧
      (s.data.grade (trace (rem m) (univ.map f)) : ℕ∞) = s.K (rem m)

omit [LinearOrder J] in
theorem exists_code (s : System X) (m : X → Mark J) : ∃ c, HasCode s m c := by
  by_cases high : s.K (rem m) = ⊤
  · exact ⟨none,high⟩
  obtain ⟨B,h⟩ := s.exists_attaining_block high
  obtain ⟨f,hf⟩ := exists_enum B.val
  exact ⟨some ⟨_,enumerate s.data f,m ∘ f⟩,f,Realizes.of_enum _ _ _ (hf.symm ▸ B.property),
    by rw [hf]; exact h⟩

theorem iso_of_code [Countable X] [Countable Y] [Infinite X] [Infinite Y] [WellFoundedLT J]
    (join : Prescribed J) (left : Cut s m Set.univ) (right : Cut t l Set.univ)
    (hs : ¬ s.Active (rem m)) (ht : ¬ t.Active (rem l))
    {c : Code J} (a : HasCode s m c) (b : HasCode t l c) : Nonempty (Iso s t) := by
  rcases c with _ | ⟨n,A,v⟩
  · obtain ⟨e,_⟩ := (unbounded join right b ht).iso (unbounded join left a hs)
    exact ⟨e⟩
  · obtain ⟨f,hf,af⟩ := a
    obtain ⟨g,hg,ag⟩ := b
    let p : BlockMatch s t := ⟨n,f,g,hf.closed,
      fun B => (hf.part B).symm.trans (hg.part B),
      fun B => (hg.grade B).trans (hf.grade B).symm,
      fun B x => (hg.row B x).trans (hf.row B x).symm⟩
    exact bounded join left right p (fun x => (hg.label x).trans (hf.label x).symm) af ag

open Ordinal

variable {α : Ordinal.{0}}

abbrev FiniteCode := Σ n : ℕ, Data (Fin n)

noncomputable def finiteCode (s : System X) [Finite X] : FiniteCode :=
  let _ := Fintype.ofFinite X
  ⟨_,enumerate s.data (Fintype.equivFin X).symm.toEmbedding⟩

private theorem finite_spec (s : System X) [Finite X] :
    ∃ f : Fin (finiteCode s).1 ≃ X, enumerate s.data f.toEmbedding = (finiteCode s).2 := by
  let _ := Fintype.ofFinite X
  exact ⟨(Fintype.equivFin X).symm,rfl⟩

/-- A table on the entire finite carrier determines the system, including
when the enumeration has length zero. -/
theorem finite_iso [Finite X] [Finite Y] (eq : finiteCode s = finiteCode t) :
    Nonempty (Iso s t) := by
  let _ := Fintype.ofFinite X
  obtain ⟨g,hg⟩ := finite_spec t
  have fs := finite_spec s
  rw [eq] at fs
  obtain ⟨f,hf⟩ := fs
  have same := hf.trans hg.symm
  let e := f.symm.trans g
  have comp : f.toEmbedding.trans e.toEmbedding = g.toEmbedding :=
    Function.Embedding.ext fun x => by simp [e]
  have pull (B : Finset X) : ∃ U : Finset (Fin (finiteCode t).1), B = U.map f.toEmbedding := by
    obtain ⟨U,_,h⟩ := subset_map_iff.mp (show B ⊆ univ.map f.toEmbedding by
      rw [map_univ_equiv]; exact subset_univ _)
    exact ⟨U,h⟩
  refine ⟨⟨e,?_,?_,?_⟩⟩
  · intro B
    obtain ⟨U,rfl⟩ := pull B
    rw [map_map,comp]
    exact Iff.of_eq (congrArg (fun p => p.part U) same)
  · intro B
    obtain ⟨U,rfl⟩ := pull B
    rw [map_map,comp]
    exact congrArg (fun p => p.grade U) same.symm
  · intro B x
    obtain ⟨U,rfl⟩ := pull B
    obtain ⟨y,rfl⟩ := f.surjective x
    rw [map_map,comp,show e (f y) = g y by simp [e]]
    exact congrArg (fun p => p.row U y) same.symm

/-- The code is chosen from the same countable set for every carrier. -/
noncomputable def tag (s : System X) (α : Ordinal.{0}) : FiniteCode ⊕ Code α.ToType :=
  if _h : Finite X then .inl (finiteCode s) else .inr (exists_code s (marks s α)).choose

theorem tag_iso [Countable X] [Countable Y] (join : Prescribed α.ToType)
    (hs : s.IsHeight α) (ht : t.IsHeight α) (eq : tag s α = tag t α) :
    Nonempty (Iso s t) := by
  unfold tag at eq
  split at eq <;> split at eq
  · exact finite_iso (Sum.inl.inj eq)
  · contradiction
  · contradiction
  · rename_i hx hy
    have : Infinite X := ⟨hx⟩
    have : Infinite Y := ⟨hy⟩
    have a := (exists_code s (marks s α)).choose_spec
    rw [Sum.inr.inj eq] at a
    exact iso_of_code join (cut_of_active hs.2) (cut_of_active ht.2)
      (by rw [rem_marks]; exact hs.1) (by rw [rem_marks]; exact ht.1) a
      (exists_code t (marks t α)).choose_spec

theorem tag_countable (h : α < ω₁) : Countable (FiniteCode ⊕ Code α.ToType) := by
  have := (Cardinal.countable_Iio_of_lt_omega_one h).to_subtype
  let : Countable α.ToType :=
    Function.Injective.countable (Ordinal.ToType.mk (o := α)).symm.injective
  unfold FiniteCode Code
  infer_instance

noncomputable def index (h : α < ω₁) (s : System X) : ℕ :=
  let _ := tag_countable h
  (Countable.exists_injective_nat _).choose (tag s α)

theorem index_iso_of_prescribed [Countable X] [Countable Y] (join : Prescribed α.ToType)
    {h : α < ω₁} (hs : s.IsHeight α) (ht : t.IsHeight α) (eq : index h s = index h t) :
    Nonempty (Iso s t) := by
  have := tag_countable h
  exact tag_iso join hs ht ((Countable.exists_injective_nat _).choose_spec eq)

/-- A single natural number at fixed height suffices to distinguish
isomorphism types, uniformly across all countable carriers. -/
theorem index_iso [Countable X] [Countable Y] {h : α < ω₁}
    (hs : s.IsHeight α) (ht : t.IsHeight α) (eq : index h s = index h t) :
    Nonempty (Iso s t) :=
  index_iso_of_prescribed (prescribed _) hs ht eq

theorem countable_family {I : Type*} {V : I → Type} [∀ i, DecidableEq (V i)]
    [∀ i, Countable (V i)] (p : ∀ i, System (V i)) (h : α < ω₁)
    (height : ∀ i, (p i).IsHeight α)
    (sep : ∀ i j, Nonempty (Iso (p i) (p j)) → i = j) : Countable I := by
  have inj : Function.Injective (fun i => index h (p i)) :=
    fun i j e => sep i j (index_iso (height i) (height j) e)
  exact inj.countable

/-- All infinite countable systems stopping unboundedly at the same
ordinal are isomorphic, even with their canonical labels. -/
theorem unbounded_iso [Countable X] [Countable Y] [Infinite X] [Infinite Y]
    (hs : s.IsHeight α) (ht : t.IsHeight α)
    (ks : s.K (s.remaining α) = ⊤) (kt : t.K (t.remaining α) = ⊤) :
    ∃ e : Iso s t, ∀ x, marks t α (e x) = marks s α x := by
  have g := unbounded (prescribed _) (cut_of_active hs.2)
    (by rwa [rem_marks]) (by rw [rem_marks]; exact hs.1)
  have h := unbounded (prescribed _) (cut_of_active ht.2)
    (by rwa [rem_marks]) (by rw [rem_marks]; exact ht.1)
  exact h.iso g

/-- A match of the labelled attaining blocks suffices at a bounded stop. -/
theorem bounded_iso [Countable X] [Countable Y] [Infinite X] [Infinite Y]
    (hs : s.IsHeight α) (ht : t.IsHeight α) (p : BlockMatch s t)
    (hp : Agrees (marks s α) (marks t α) p)
    (a : p.Attains (s.remaining α)) (b : p.flip.Attains (t.remaining α)) :
    Nonempty (Iso s t) :=
  bounded (prescribed _) (cut_of_active hs.2) (cut_of_active ht.2) p hp
    (by rwa [rem_marks]) (by rwa [rem_marks])

end Unsigned.System.Terminal

end VCSimpler.FO
