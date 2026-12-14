module

public import VCSimpler.FO.UnsignedPushout
public import VCSimpler.FO.UnsignedLift

/-! # Lifting a finite set of occupied rounds in increasing order -/

@[expose] public section

namespace VCSimpler.FO

namespace Unsigned.LabelLift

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
  refine ⟨v,?_,?_,?_,?_⟩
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
  · have ev : last v = last w ∩ last q := by
      ext x
      rw [mem_inter,mem_last,mem_last,mem_last]
      cases e : w x <;> simp [v,e]
    rwa [ev]
  · intro j hj
    rcases mem_insert.mp hj with rfl | js
    · have mv : mask v j = last w := by
        ext x
        rw [mem_mask,mem_last]
        cases e : w x with
        | none =>
          rw [vn x e]
          cases t : q x with
          | none => exact iff_of_true trivial rfl
          | some z =>
            obtain ⟨k,b⟩ := z
            exact iff_of_true (show j ≤ k from (supp x k b t).ge) rfl
        | some z =>
          obtain ⟨k,b⟩ := z
          rw [vs x k b e]
          exact iff_of_false (less k (done.supp x k b e)).not_ge (by simp)
      have sv : seq v j = cut (last w) (times q j) := by
        funext t
        unfold seq cut Tables.threshold
        rw [mv]
        exact filter_congr fun x hx => by simp only [times,vn x (mem_last.mp hx)]
      rwa [mv,sv]
    · have point (x) : present j (v x) ↔ present j (w x) := by
        cases e : w x with
        | some z => simp [v,e]
        | none =>
          rw [vn x e]
          cases t : q x with
          | none => rfl
          | some z =>
            obtain ⟨k,b⟩ := z
            rw [supp x k b t]
            exact iff_of_true (less j js).le trivial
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
    refine ⟨fun _ => none,by simp [Supported],by simp,?_,by simp⟩
    simpa [last] using eq
  | insert i s less ih =>
    have prev : Initial l s := by
      intro x j d e k hk le
      have t := init x j d e k (mem_insert_of_mem hk) le
      exact (mem_insert.mp t).resolve_left (le.trans_lt (less k hk)).ne
    obtain ⟨w,done⟩ := ih prev
    exact advance h ha lab i less init done

/-- An equal-grade side lifts its labels to the whole block, with equality
again on the unlabelled remainders. -/
theorem onSide (h : Laws F) (ha : F.part A) (lab : OnSide F A l)
    (eq : F.grade univ = F.grade A) :
    ∃ w, Labelled F w ∧ (∀ x ∈ A, w x = l x) ∧
      F.grade (last w) = F.grade (last w ∩ A) := by
  let s : Finset J := univ.biUnion fun x => ((l x).map Prod.fst).toFinset
  have all : Supported l s := by
    intro x j d e
    exact mem_biUnion.mpr ⟨x,mem_univ _,by simp [e]⟩
  obtain ⟨w,done⟩ := process h ha lab eq (show Initial l s from
    fun x j d e _ _ _ => all x j d e)
  refine ⟨w,of_whole h ?_,?_,done.grade⟩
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

theorem extend {a : ℕ} {p : Data (Fin a)} {u : Fin a → Mark J}
    (h : Laws F) (hu : Labelled p u) (j : Embedding p F)
    (eq : F.grade univ = p.grade univ) :
    ∃ w, Labelled F w ∧ (∀ x, w (j x) = u x) ∧ F.grade (last w) = p.grade (last u) := by
  let l : Fin n → Mark J := fun y => if m : y ∈ Set.range j then u m.choose else none
  have point (x) : l (j x) = u x := by
    have m : j x ∈ Set.range j := ⟨x,rfl⟩
    simp only [l,dite_eq_left m,j.toEmbedding.injective m.choose_spec]
  have comp : l ∘ j.toEmbedding = u := funext point
  have data : p = enumerate F j.toEmbedding := j.eq_pullback
  have lab : Labelled (enumerate F j.toEmbedding) (l ∘ j.toEmbedding) := by
    rwa [← data,comp]
  obtain ⟨w,hw,agree,grade⟩ := onSide h j.image_part (enum_side h j.image_part lab)
    (eq.trans (j.grade univ).symm)
  have ev (x) : w (j x) = u x :=
    (agree _ (mem_map_of_mem j.toEmbedding (mem_univ x))).trans (point x)
  refine ⟨w,hw,ev,?_⟩
  rw [grade,← last_map,show w ∘ j.toEmbedding = u from funext ev,j.grade]

theorem liftLabels (J : Type) [LinearOrder J] : Completion.LiftLabels J := by
  intro a d A D u _ hu hd _ j eq
  exact extend hd.laws hu j eq

/-- Ordinary amalgamation of admissible labelled finite blocks over any linear order. -/
theorem amalgamation (J : Type) [LinearOrder J] : Amalgamation J :=
  Pushout.amalgamation (liftLabels J)

/-- Existence of the generic labelled system on the naturals. -/
theorem generic (J : Type) [LinearOrder J] [Countable J] :
    ∃ (s : System ℕ) (marks : ℕ → Mark J), Generic s marks :=
  exists_generic (amalgamation J)

/-- Completion for either prescribed final case, stated in the coordinates
of the raw union. The embedding of the carrier preserves both side maps,
the labels, the final grade and all old final entries. -/
theorem finishJoined {c d : ℕ} {p q : Data (Fin n)}
    {f : Fin c ↪ Fin n} {g : Fin d ↪ Fin n}
    (hc : Admissible (enumerate p f)) (hd : Admissible (enumerate q g))
    (h : Joined p q (univ.map f) (univ.map g) l F) :
    ∃ k, ∃ (G : Data (Fin k)) (w : Fin k → Mark J) (r : Fin n ↪ Fin k),
      Admissible G ∧ Labelled G w ∧ (∀ x, w (r x) = l x) ∧
      G.grade (last w) = p.grade (last l ∩ univ.map f) ∧
      (∀ x ∈ last l, G.row (last w) (r x) = F.row (last l) x) ∧
      (∀ x ∈ last l ∩ univ.map f, G.row (last w) (r x) = p.row (last l ∩ univ.map f) x) ∧
      ∃ (u : Embedding (enumerate p f) G) (v : Embedding (enumerate q g) G),
        (∀ x, u x = r (f x)) ∧ ∀ y, v y = r (g y) := by
  let a : Embedding (enumerate p f) p := Embedding.pullback p f hc.laws.whole
  let b : Embedding (enumerate q g) q := Embedding.pullback q g hd.laws.whole
  let i := Pushout.into a h.left
  let j := Pushout.into b h.right
  have sides : Completion.Inherited i j := by
    intro E he lt
    rcases (h.parts E).mp he with rfl | ⟨s,_⟩ | ⟨s,_⟩
    · simp at lt
    · exact Or.inl s
    · exact Or.inr s
  obtain ⟨k,G,w,adm,lab,u,v,r,hr,hu,hv,grade,row⟩ :=
    Completion.finish (Completion.attach (Pushout.rawUnion J) (liftLabels J))
      hc hd h.laws h.labelled i j sides
  exact ⟨k,G,w,r,adm,lab,hr,grade.trans h.grade,row,
    fun x hx => (row x (mem_inter.mp hx).1).trans (h.row x hx),u,v,hu,hv⟩

end Unsigned.LabelLift

end VCSimpler.FO
