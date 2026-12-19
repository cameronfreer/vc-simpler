module

public import VCSimpler.FO.UnsignedLabelLift

/-! # Equal-grade label lifts preserving every remainder

The round induction here strengthens the private induction of
`UnsignedLabelLift` with a grade invariant for every initial segment.
The occupied rounds come from the root. -/

@[expose] public section
namespace VCSimpler.FO.Unsigned.FaceCompletion


open Finset UnsignedCode System.LinearLabels VCSimpler.FO.Unsigned.Union
open VCSimpler.FO.Unsigned.Union.Rounds
open VCSimpler.FO.Unsigned.System (trace)
open scoped Classical ENat

variable {J : Type} [LinearOrder J] {n : ℕ} {F : Data (Fin n)}
  {A B : Finset (Fin n)} {l w : Fin n → Mark J} {s : Finset J}

omit [LinearOrder J] in
private theorem mem_last {x} : x ∈ last w ↔ w x = none := by simp [last]

private theorem mem_mask {i : J} {x} : x ∈ mask w i ↔ present i (w x) := by
  rw [mask,System.mem_trace]
  exact ⟨And.right,fun h => ⟨mem_univ _,h⟩⟩

private theorem mem_seq {i : J} {x t} :
    x ∈ seq w i t ↔ present i (w x) ∧ (t : ℕ∞) ≤ time i (w x) := by
  rw [seq,cut,Tables.mem_threshold,mem_mask]
  rfl

private theorem encode (i : J) {r : ℕ → Finset (Fin n)}
    (h : Legal F.part F.grade F.cuts B r) (x : Fin n) :
    ∃ z : Mark J, (∀ j d, z = some (j,d) → j = i) ∧
      (x ∈ B → ∀ t : ℕ, (t : ℕ∞) ≤ time i z ↔ x ∈ r t) := by
  by_cases h' : ∃ t, x ∉ r t
  · let k := Nat.find h'
    have bad : x ∉ r k := Nat.find_spec h'
    by_cases hx : x ∈ B
    · have pos : 1 < k := by
        by_contra! le
        rw [h.positive k le] at bad
        contradiction
      refine ⟨some (i,⟨k-1,by omega⟩),by rintro j d e; cases e; rfl,fun _ t => ?_⟩
      simp only [time,ite_true,ENat.natCast_le_natCast]
      change t ≤ k - 1 ↔ _
      constructor
      · intro le
        exact Classical.byContradiction fun hn => (show k ≤ t from Nat.find_min' h' hn).not_gt (by omega)
      · intro hit
        by_contra! lt
        exact bad (h.subset (show k ≤ t by omega) hit)
    · exact ⟨none,by simp,fun a => (hx a).elim⟩
  · push Not at h'
    exact ⟨none,by simp,fun _ t => iff_of_true le_top (h' t)⟩

private theorem one (h : Laws F) (ha : F.part A) (eq : F.grade B = F.grade (B ∩ A))
    (i : J) (root : Legal F.part F.grade F.cuts (B ∩ A) (fun t => seq l i t ∩ A)) :
    ∃ q : Fin n → Mark J, (∀ x j d, q x = some (j,d) → j = i) ∧
      Legal F.part F.grade F.cuts B (cut B (times q i)) ∧
      (∀ x ∈ B ∩ A, ∀ t : ℕ, (t : ℕ∞) ≤ time i (q x) ↔ x ∈ seq l i t) ∧
      F.grade (B ∩ last q) = F.grade (B ∩ last q ∩ A) := by
  have zero : F.grade B = 0 → B = ∅ := by
    intro e
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (F.positive hx).not_ge ((F.le hx).trans e.le)
  have agree (t) (_ : t ≤ F.grade B) : F.cuts B t ∩ A = F.cuts (B ∩ A) t := by
    ext x
    simp only [Data.cuts,mem_inter,mem_filter]
    constructor
    · rintro ⟨⟨hb,ht⟩,ax⟩
      exact ⟨⟨hb,ax⟩,by rwa [← h.agree B A ha eq.symm x (mem_inter.mpr ⟨hb,ax⟩)]⟩
    · rintro ⟨⟨hb,ax⟩,ht⟩
      exact ⟨⟨hb,by rwa [h.agree B A ha eq.symm x (mem_inter.mpr ⟨hb,ax⟩)]⟩,ax⟩
  obtain ⟨r,hr⟩ := root.lift_of_grade_eq eq.symm zero (h.whole_legal B)
    (fun W _ => h.lifts W A ha) agree
  choose q supp read using encode i hr.legal
  have sub (t) : r t ⊆ B := (hr.legal.subset (Nat.zero_le t)).trans
    (hr.legal.positive 0 (by decide)).subset
  have cut_eq : cut B (times q i) = r := by
    funext t
    ext x
    rw [cut,Tables.mem_threshold]
    exact ⟨fun a => (read x a.1 t).mp a.2,fun a => ⟨sub t a,(read x (sub t a) t).mpr a⟩⟩
  refine ⟨q,supp,cut_eq.symm ▸ hr.legal,?_,?_⟩
  · intro x hx t
    obtain ⟨hb,ax⟩ := mem_inter.mp hx
    rw [read x hb]
    have test := hr.trace t
    exact ⟨fun a => (mem_inter.mp (test ▸ mem_inter.mpr ⟨a,ax⟩ : x ∈ seq l i t ∩ A)).1,
      fun a => (mem_inter.mp (test.symm ▸ mem_inter.mpr ⟨a,ax⟩ : x ∈ r t ∩ A)).1⟩
  · obtain ⟨W,hw,_,g⟩ := hr.survivors
    suffices B ∩ last q = W by rwa [this]
    ext x
    rw [mem_inter,mem_last,hw]
    constructor
    · rintro ⟨hb,e⟩ t
      apply (read x hb t).mp
      rw [e,time]
      exact le_top
    · intro all
      have hb := sub 0 (all 0)
      refine ⟨hb,?_⟩
      cases e : q x with
      | none => rfl
      | some v =>
        obtain ⟨j,d⟩ := v
        have bad := (read x hb _).mpr (all (d.val+1))
        rw [e,supp x j d e] at bad
        simp only [time,ite_true,ENat.natCast_le_natCast] at bad
        omega

private def Supported (w : Fin n → Mark J) (s : Finset J) : Prop :=
  ∀ x j d, w x = some (j,d) → j ∈ s

private def Initial (l : Fin n → Mark J) (s : Finset J) : Prop :=
  ∀ x j d, l x = some (j,d) → ∀ i ∈ s, j ≤ i → j ∈ s

private structure Done (F : Data (Fin n)) (A : Finset (Fin n)) (l w : Fin n → Mark J)
    (s : Finset J) : Prop where
  supp : Supported w s
  root : ∀ x ∈ A, ∀ j d, w x = some (j,d) ↔ l x = some (j,d) ∧ j ∈ s
  grade : F.grade (last w) = F.grade (last w ∩ A)
  masks : ∀ i, F.grade (mask w i) = F.grade (mask w i ∩ A)
  legal : ∀ i ∈ s, Legal F.part F.grade F.cuts (mask w i) (seq w i)

private theorem stamp (i : J) (z : Mark J) (d : ℕ+) :
    z = some (i,d) ↔ (d.val : ℕ∞) ≤ time i z ∧ ¬ ((d.val+1 : ℕ) : ℕ∞) ≤ time i z := by
  rcases z with _ | ⟨j,b⟩
  · simp [time]
  by_cases e : j = i
  · subst j
    simp only [time,ite_true,ENat.natCast_le_natCast]
    constructor
    · intro eq
      cases eq
      omega
    · intro h
      rw [show b = d from Subtype.ext (show b.val = d.val from le_antisymm (Nat.le_of_lt_succ (not_le.mp h.2)) h.1)]
  · simp [time,e,Prod.mk.injEq]

private theorem advance (h : Laws F) (ha : F.part A) (lab : OnSide F A l)
    (i : J) (less : ∀ j ∈ s, j < i) (init : Initial l (insert i s))
    (done : Done F A l w s) : ∃ v, Done F A l v (insert i s) := by
  have rootMask (x) (ax : x ∈ A) : w x = none ↔ present i (l x) := by
    constructor
    · intro e
      cases t : l x with
      | none => trivial
      | some z =>
        obtain ⟨j,d⟩ := z
        change i ≤ j
        by_contra! lt
        have js := (mem_insert.mp (init x j d t i (mem_insert_self ..) lt.le)).resolve_left lt.ne
        have bad := (done.root x ax j d).mpr ⟨t,js⟩
        rw [e] at bad
        contradiction
    · intro p
      cases e : w x with
      | none => rfl
      | some z =>
        obtain ⟨j,d⟩ := z
        obtain ⟨t,js⟩ := (done.root x ax j d).mp e
        rw [t] at p
        exact ((less j js).not_ge p).elim
  have eq : last w ∩ A = trace (start l i) A := by
    ext x
    rw [mem_inter,mem_last,System.mem_trace]
    exact ⟨fun z => ⟨z.2,(rootMask x z.2).mp z.1⟩,
      fun z => ⟨(rootMask x z.1).mpr z.2,z.1⟩⟩
  have root : Legal F.part F.grade F.cuts (last w ∩ A) (fun t => seq l i t ∩ A) := by
    simp only [eq,seq_inter]
    exact lab i
  obtain ⟨q,supp,leg,read,gr⟩ := one h ha done.grade i root
  let v := fun x => (w x).or (q x)
  have vn (x) (e : w x = none) : v x = q x := by simp [v,e]
  have vs (x j d) (e : w x = some (j,d)) : v x = some (j,d) := by simp [v,e]
  have ev : last v = last w ∩ last q := by
    ext x
    rw [mem_inter,mem_last,mem_last,mem_last]
    cases e : w x <;> simp [v,e]
  have before (j) (ji : j < i) (x) : present j (v x) ↔ present j (w x) := by
    cases e : w x with
    | some z => simp [v,e]
    | none =>
      rw [vn x e]
      cases t : q x with
      | none => exact iff_of_true trivial trivial
      | some z =>
        obtain ⟨k,b⟩ := z
        rw [supp x k b t]
        exact iff_of_true ji.le trivial
  have mv : mask v i = last w := by
    ext x
    rw [mem_mask,mem_last]
    cases e : w x with
    | none =>
      rw [vn x e]
      cases t : q x with
      | none => exact iff_of_true trivial rfl
      | some z =>
        obtain ⟨k,b⟩ := z
        exact iff_of_true (show i ≤ k from (supp x k b t).ge) rfl
    | some z =>
      obtain ⟨k,b⟩ := z
      rw [vs x k b e]
      exact iff_of_false (less k (done.supp x k b e)).not_ge (by simp)
  refine ⟨v,?_,?_,?_,?_,?_⟩
  · intro x j d hv
    cases e : w x with
    | none => exact mem_insert.mpr (.inl (supp x j d ((vn x e).symm.trans hv)))
    | some z =>
      rw [show v x = w x by simp [v,e]] at hv
      exact mem_insert_of_mem (done.supp x j d hv)
  · intro x ax j d
    cases e : w x with
    | some z =>
      obtain ⟨k,b⟩ := z
      rw [vs x k b e]
      have t := (done.root x ax k b).mp e
      rw [t.1]
      exact ⟨fun z => ⟨z,by cases z; exact mem_insert_of_mem t.2⟩,And.left⟩
    | none =>
      rw [vn x e]
      by_cases ji : j = i
      · subst j
        have p := (rootMask x ax).mp e
        have r := read x (mem_inter.mpr ⟨mem_last.mpr e,ax⟩)
        simp only [stamp i, r, mem_seq, p, true_and, mem_insert_self, and_true]
      · constructor
        · intro z
          exact (ji (supp x j d z)).elim
        · rintro ⟨t,m⟩
          have bad := (done.root x ax j d).mpr ⟨t,(mem_insert.mp m).resolve_left ji⟩
          rw [e] at bad
          contradiction
  · rwa [ev]
  · intro j
    rcases lt_trichotomy j i with ji | rfl | ij
    · have old : mask v j = mask w j := by ext x; rw [mem_mask,mem_mask,before _ ji]
      rw [old]; exact done.masks j
    · rw [mv]; exact done.grade
    have after : mask v j = last v := by
      ext x
      rw [mem_mask,mem_last]
      cases e : w x with
      | some z =>
        obtain ⟨k,b⟩ := z
        rw [vs x k b e]
        exact iff_of_false ((less k (done.supp x k b e)).trans ij).not_ge (by simp)
      | none =>
        rw [vn x e]
        cases t : q x with
        | none => exact iff_of_true trivial rfl
        | some z =>
          obtain ⟨k,b⟩ := z
          rw [supp x k b t]
          exact iff_of_false ij.not_ge (by simp)
    rwa [after,ev]
  · intro j hj
    rcases mem_insert.mp hj with rfl | js
    · have sv : seq v j = cut (last w) (times q j) := by
        funext t
        unfold seq cut Tables.threshold
        rw [mv]
        exact filter_congr fun x hx => by simp only [times,vn x (mem_last.mp hx)]
      rwa [mv,sv]
    · have point := before j (less j js)
      have mv : mask v j = mask w j := by ext x; rw [mem_mask,mem_mask,point]
      have sv : seq v j = seq w j := by
        funext t
        ext x
        rw [mem_seq,mem_seq,point]
        cases e : w x with
        | some z => simp [v,e]
        | none =>
          rw [vn x e]
          cases r : q x with
          | none => rfl
          | some z =>
            obtain ⟨k,b⟩ := z
            simp [time,supp x k b r,(less j js).ne']
      rw [mv,sv]
      exact done.legal j js

private theorem process (h : Laws F) (ha : F.part A) (lab : OnSide F A l)
    (eq : F.grade univ = F.grade A) (init : Initial l s) :
    ∃ w, Done F A l w s := by
  induction s using Finset.induction_on_max with
  | empty =>
    refine ⟨fun _ => none,by simp [Supported],by simp,?_,?_,by simp⟩
    · simpa [last] using eq
    intro i
    have em : mask (fun _ : Fin n => (none : Mark J)) i = univ := by
      ext x; simp [mem_mask,present]
    rw [em,univ_inter]; exact eq
  | insert i s less ih =>
    have prev : Initial l s := by
      intro x j d e k hk le
      have t := init x j d e k (mem_insert_of_mem hk) le
      exact (mem_insert.mp t).resolve_left (le.trans_lt (less k hk)).ne
    obtain ⟨w,done⟩ := ih prev
    exact advance h ha lab i less init done

/-- An equal-grade side lifts its labels to the whole block, with equality
again on the unlabelled remainders. -/
theorem liftSide (h : Laws F) (ha : F.part A) (lab : OnSide F A l)
    (eq : F.grade univ = F.grade A) :
    ∃ w, Labelled F w ∧ (∀ x ∈ A, w x = l x) ∧
      F.grade (last w) = F.grade (last w ∩ A) ∧
      (∀ i, F.grade (mask w i) = F.grade (mask w i ∩ A)) ∧
      ∀ x i d, w x = some (i,d) → ∃ y b, l y = some (i,b) := by
  let s : Finset J := univ.biUnion fun x => ((l x).map Prod.fst).toFinset
  have all : Supported l s := by
    intro x j d e
    exact mem_biUnion.mpr ⟨x,mem_univ _,by simp [e]⟩
  obtain ⟨w,done⟩ := process h ha lab eq (show Initial l s from
    fun x j d e _ _ _ => all x j d e)
  refine ⟨w,of_whole h ?_,?_,done.grade,done.masks,?_⟩
  · intro i
    by_cases hi : i ∈ s
    · exact done.legal i hi
    have const (t) : seq w i t = mask w i := by
      ext x
      rw [mem_seq,mem_mask]
      refine and_iff_left_of_imp fun _ => ?_
      cases e : w x with
      | none => exact le_top
      | some z =>
        obtain ⟨j,d⟩ := z
        have ne : j ≠ i := fun e' => hi (e' ▸ done.supp x j d e)
        simp [time,ne]
    rw [show seq w i = fun _ => mask w i from funext const]
    exact ⟨fun _ _ => rfl,fun _ => Subset.refl _,Or.inr (fun _ _ => rfl),
      Change.refl _,fun _ _ => Change.refl _⟩
  · intro x ax
    cases e : l x with
    | none =>
      cases z : w x with
      | none => rfl
      | some v =>
        obtain ⟨j,d⟩ := v
        have bad := ((done.root x ax j d).mp z).1
        rw [e] at bad
        contradiction
    | some v =>
      obtain ⟨j,d⟩ := v
      exact (done.root x ax j d).mpr ⟨e,all x j d e⟩

  · intro x i d e
    obtain ⟨y,_,hit⟩ := mem_biUnion.mp (done.supp _ _ _ e)
    cases hy : l y with
    | none => simp [hy] at hit
    | some z =>
      obtain ⟨k,b⟩ := z
      have same : i = k := by simpa [hy] using hit
      exact ⟨y,b,by rw [same,hy]⟩

theorem mask_map {c : ℕ} (w : Fin n → Mark J) (f : Fin c ↪ Fin n) (i : J) :
    (mask (w ∘ f) i).map f = mask w i ∩ univ.map f := by
  rw [mask_inter]
  unfold mask trace
  rw [filter_map]
  exact congrArg (Finset.map f) (filter_congr fun _ _ => Iff.rfl)

theorem liftLabels {a : ℕ} {p : Data (Fin a)} {u : Fin a → Mark J}
    (h : Laws F) (hu : Labelled p u) (j : Embedding p F)
    (eq : F.grade univ = p.grade univ) :
    ∃ w, Labelled F w ∧ (∀ x, w (j x) = u x) ∧ F.grade (last w) = p.grade (last u) ∧
      (∀ i, F.grade (mask w i) = p.grade (mask u i)) ∧
      ∀ x i d, w x = some (i,d) → ∃ y b, u y = some (i,b) := by
  let l : Fin n → Mark J := fun y => if m : y ∈ Set.range j then u m.choose else none
  have point (x) : l (j x) = u x := by
    have m : j x ∈ Set.range j := ⟨x,rfl⟩
    simp only [l,dite_eq_left m,j.toEmbedding.injective m.choose_spec]
  have comp : l ∘ j.toEmbedding = u := funext point
  have data : p = enumerate F j.toEmbedding := j.eq_pullback
  have lab : Labelled (enumerate F j.toEmbedding) (l ∘ j.toEmbedding) := by
    rwa [← data,comp]
  obtain ⟨w,hw,agree,grade,masks,supp⟩ := liftSide h j.image_part (enum_side h j.image_part lab)
    (eq.trans (j.grade univ).symm)
  have ev (x) : w (j x) = u x :=
    (agree _ (mem_map_of_mem j.toEmbedding (mem_univ x))).trans (point x)
  have comp' : w ∘ j.toEmbedding = u := funext ev
  refine ⟨w,hw,ev,by rw [grade,← last_map,comp',j.grade],?_,?_⟩
  · intro i; rw [masks i,← mask_map,comp',j.grade]
  · intro x i d e
    obtain ⟨y,b,hy⟩ := supp x i d e
    unfold l at hy
    split at hy
    · exact ⟨_,_,hy⟩
    · contradiction
end VCSimpler.FO.Unsigned.FaceCompletion
