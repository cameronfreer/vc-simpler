module

public import VCSimpler.FO.UnsignedAtlas
public import VCSimpler.FO.UnsignedReduct
public import VCSimpler.FO.UnsignedUnionRounds

/-! # Receiving a block over a root in an infinite unsigned system -/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.LinearLabels

open Finset UnsignedCode Union.Rounds
open scoped Classical

variable {X J : Type} [DecidableEq X] [LinearOrder J] {s : System X}
  {a d n : ℕ} {A : Data (Fin a)} {D : Data (Fin d)} {f : Fin a ↪ X}
  {m : X → Mark J} {v : Fin a → Mark J} {w : Fin d → Mark J}

namespace Realizes
omit [LinearOrder J]

theorem of_enum (s : System X) (m : X → Mark J) (f : Fin a ↪ X)
    (cl : s.data.part (univ.map f)) :
    Realizes s m (enumerate s.data f) (m ∘ f) f :=
  ⟨cl,fun _ => Iff.rfl,fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

theorem relabel {I : Type} {b : X → Mark I} {u : Fin a → Mark I}
    (h : Realizes s m A v f) (lab : ∀ i, b (f i) = u i) : Realizes s b A u f :=
  ⟨h.closed,h.part,h.grade,h.row,lab⟩

theorem restrict {g : Fin d ↪ X} (h : Realizes s m D w g)
    (i : UnsignedCode.Embedding A D) (lab : ∀ x, w (i x) = v x) :
    Realizes s m A v (i.toEmbedding.trans g) := by
  refine ⟨?_,?_,?_,?_,fun x => (h.label (i x)).trans (lab x)⟩
  · rw [← map_map]; exact (h.part _).mp i.image_part
  · intro B; rw [← map_map,← h.part,i.part]
  · intro B; rw [← map_map,h.grade,i.grade]
  · intro B x; rw [← map_map]; exact (h.row _ _).trans (i.row _ _)

theorem inside {g : Fin d ↪ X} (h : Realizes s m A v f)
    (sub : univ.map f ⊆ univ.map g) :
    ∃ i : UnsignedCode.Embedding A (enumerate s.data g), ∀ x, g (i x) = f x := by
  obtain ⟨u,eq⟩ := Atlas.factor sub
  have same : A = (enumerate s.data g).pullback u := by
    rw [h.table_eq,← s.nested,eq]
  have cl : (enumerate s.data g).part (univ.map u) := by
    change s.data.part ((univ.map u).map g)
    rw [map_map,eq]; exact h.closed
  subst A
  exact ⟨UnsignedCode.Embedding.pullback _ u cl,fun x => DFunLike.congr_fun eq x⟩

end Realizes

namespace Copy

def Receives (s : System X) (m : X → Mark J) (i : UnsignedCode.Embedding A D)
    (f : Fin a ↪ X) (w : Fin d → Mark J) : Prop :=
  ∃ g : Fin d ↪ X, Realizes s m D w g ∧ ∀ x, g (i x) = f x

theorem larger [Infinite X] (s : System X) (B : Finset X) (d : ℕ) :
    ∃ E : s.Block, B ⊆ E.val ∧ d < E.val.card := by
  obtain ⟨U,eq⟩ := Infinite.exists_subset_card_eq X (d+1)
  obtain ⟨E,cl,sub⟩ := s.cover (B ∪ U)
  exact ⟨⟨E,cl⟩,subset_union_left.trans sub,
    (show d < U.card by omega).trans_le (card_le_card (subset_union_right.trans sub))⟩

omit [LinearOrder J] in
/-- Two successive covers suffice. The first admits the request by size
inside the second. No extension or amalgamation property is assumed. -/
theorem full_grade [Infinite X] (root : Realizes s m A v f)
    (i : UnsignedCode.Embedding A D) (adm : Admissible D)
    (eq : D.grade univ = A.grade univ) :
    ∃ g : Fin d ↪ X, Realizes s m D (m ∘ g) g ∧ ∀ x, g (i x) = f x := by
  obtain ⟨E,sub,big⟩ := larger s (univ.map f) d
  obtain ⟨F,ef,lt⟩ := larger s E.val E.val.card
  obtain ⟨u,hu⟩ := exists_enum F.val
  rw [← hu] at ef
  obtain ⟨B,_,hb⟩ := subset_map_iff.mp ef
  have cl : s.data.part (univ.map u) := hu.symm ▸ F.property
  have part : (enumerate s.data u).part B := by
    change s.data.part (B.map u); rw [← hb]; exact E.property
  have card : B.card = E.val.card := by simpa using congrArg Finset.card hb.symm
  obtain ⟨j,hj⟩ := root.inside (sub.trans ef)
  have js : j.range ⊆ B := by
    apply (map_subset_map (f := u)).mp
    rw [← hb]
    have same : j.toEmbedding.trans u = f := Function.Embedding.ext hj
    unfold UnsignedCode.Embedding.range
    rwa [map_map,same]
  obtain ⟨k,hk⟩ := (s.admitted u cl).copy part (card ▸ lt) j js (card ▸ big) adm i eq
  have h := (Realizes.of_enum s m u cl).restrict k (v := m ∘ k.toEmbedding.trans u)
    (fun _ => rfl)
  exact ⟨_,h,fun x => (congrArg u (hk x)).trans (hj x)⟩

omit [LinearOrder J] in
theorem blank [Infinite X] (root : Realizes s (fun _ => (none : Mark J)) A (fun _ => none) f)
    (i : UnsignedCode.Embedding A D) (adm : Admissible D)
    (eq : D.grade univ = A.grade univ) :
    Receives s (fun _ => (none : Mark J)) i f (fun _ => none) :=
  full_grade root i adm eq

variable {S : Set J}

def Below (S : Set J) (w : Fin d → Mark J) : Prop :=
  ∀ x j k, w x = some (j,k) → j ∈ S

def stop (j : J) : Mark J → Mark J
  | none => none
  | some (i,k) => if i < j then some (i,k) else none

theorem stop_none (j : J) (z : Mark J) : stop j z = none ↔ present j z := by
  rcases z with _ | ⟨i,k⟩
  · simp [stop,present]
  · simp [stop,present]

theorem stop_below (j : J) (w : Fin d → Mark J) : Below (Set.Iio j) (stop j ∘ w) := by
  intro x i k hx
  simp only [Function.comp_apply] at hx
  cases e : w x with
  | none => rw [e] at hx; contradiction
  | some z =>
    obtain ⟨b,t⟩ := z
    rw [e,stop] at hx
    split at hx
    · cases hx; assumption
    · contradiction

theorem stop_stop {i j : J} (lt : i < j) (z : Mark J) : stop i (stop j z) = stop i z := by
  rcases z with _ | ⟨k,d⟩
  · rfl
  by_cases h : k < j
  · simp [stop,h]
  · simp [stop,h,show ¬k < i from fun e => h (e.trans lt)]

theorem last_stop (j : J) (w : Fin d → Mark J) : last (stop j ∘ w) = mask w j := by
  ext x
  simp [last,mask,start,stop_none]

omit [LinearOrder J] in
theorem last_inter (i : UnsignedCode.Embedding A D) :
    last w ∩ i.range = (last (w ∘ i)).map i.toEmbedding := by
  ext x
  rw [mem_inter]
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨y,_,rfl⟩ := mem_map.mp h
    exact (mem_map' _).mpr (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_map.mp h
    exact ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩,(mem_map' _).mpr (mem_univ _)⟩

/-- The actual and requested final grades agree on the distinguished root. -/
def Tie (i : UnsignedCode.Embedding A D) (w : Fin d → Mark J) : Prop :=
  D.grade (last w) = A.grade (last (w ∘ i))

omit [LinearOrder J] in
theorem Tie.trace {i : UnsignedCode.Embedding A D} (eq : Tie i w) :
    D.grade (last w ∩ i.range) = D.grade (last w) := by
  rw [last_inter,i.grade]; exact eq.symm

theorem step_chain {r : ℕ → Finset (Fin d)} {B : Finset (Fin d)} {k t : ℕ}
    (leg : Legal D.part D.grade D.cuts B r) (hi : D.grade B ≤ k) (le : k ≤ t) :
    Change D.part D.grade (r k) (r t) := by
  induction le with
  | refl => exact Change.refl _
  | step le ih => exact ih.trans (leg.step _ (hi.trans le))

/-- No additional departure can first occur on a remainder of root grade
if the root is fixed. The remainder may be a full starting mask or an
already reached threshold above its grade. -/
theorem no_loss {i : UnsignedCode.Embedding A D} (adm : Admissible D)
    (tie : Tie i w) {z : Fin d → Mark J} (leg : Labelled D z)
    (root : ∀ x, z (i x) = w (i x))
    (reach : ∀ j, (∃ x ∈ last w, ∃ k, z x = some (j,k)) →
      (∀ x ∈ last w, present j (z x)) →
      mask z j = last w ∨ ∃ H, D.grade (mask z j) ≤ H ∧ seq z j H = last w) :
    ∀ x ∈ last w, z x = none := by
  classical
  let U := (last w).biUnion fun x => ((z x).toFinset.image Prod.fst)
  have mem {x j k} (hx : x ∈ last w) (e : z x = some (j,k)) : j ∈ U :=
    mem_biUnion.mpr ⟨x,hx,by simp [e]⟩
  intro x hx
  by_contra bad
  obtain ⟨⟨j,k⟩,e⟩ := Option.ne_none_iff_exists'.mp bad
  have ne : U.Nonempty := ⟨j,mem hx e⟩
  let b := U.min' ne
  obtain ⟨y,hy,hb⟩ := mem_biUnion.mp (show b ∈ U from min'_mem _ _)
  obtain ⟨⟨c,d⟩,hc,eq⟩ := mem_image.mp hb
  change c = b at eq
  subst c
  have ey : z y = some (b,d) := by simpa using hc
  have live (a) (ha : a ∈ last w) : present b (z a) := by
    cases he : z a with
    | none => trivial
    | some p =>
      obtain ⟨u,v⟩ := p
      exact min'_le _ _ (mem ha he)
  have law : Legal D.part D.grade D.cuts (mask z b) (seq z b) := leg b univ adm.laws.whole
  have move : ∃ t, d.val < t ∧ Change D.part D.grade (last w) (seq z b t) := by
    rcases reach b ⟨y,hy,d,ey⟩ live with same | ⟨H,hi,same⟩
    · refine ⟨max (d.val+1) (D.grade (mask z b)),(Nat.lt_succ_self _).trans_le (le_max_left ..),?_⟩
      exact same ▸ Union.Rounds.reaches law (le_max_right ..)
    · refine ⟨max (d.val+1) H,(Nat.lt_succ_self _).trans_le (le_max_left ..),?_⟩
      rw [← same]; exact step_chain law hi (le_max_right ..)
  obtain ⟨t,lt,red⟩ := move
  have fix : seq z b t ∩ i.range = last w ∩ i.range := by
    refine Finset.Subset.antisymm (inter_subset_inter_right red.1) ?_
    intro a ha
    obtain ⟨ha,hr⟩ := mem_inter.mp ha
    obtain ⟨r,_,rfl⟩ := mem_map.mp hr
    have blank : z (i r) = none := (root r).trans (mem_filter.mp ha).2
    exact mem_inter.mpr ⟨last_subset z b t (mem_filter.mpr ⟨mem_univ _,blank⟩),
      (mem_map' _).mpr (mem_univ _)⟩
  have rigid := red.rigid i.image_part adm.laws.whole (subset_univ _) (subset_univ _) tie.trace fix
  have hit : y ∈ seq z b t := rigid.symm ▸ hy
  have le : (t : ℕ∞) ≤ time b (z y) := (mem_filter.mp hit).2
  simp [ey,time,lt.not_ge] at le

/-- At an empty request the unlabelled copy already has exactly the
required absence of labels. -/
theorem base [Infinite X] (legal : ∀ j, s.Lawful (start m j) (fun x => time j (m x)))
    (i : UnsignedCode.Embedding A D) (adm : Admissible D)
    (root : Realizes s m A (w ∘ i) f) (tie : Tie i w) (blank : ∀ x, w x = none) :
    Receives s m i f w := by
  have all : last w = univ := filter_true_of_mem fun x _ => blank x
  have eq := tie
  unfold Tie at eq
  rw [all,show last (w ∘ i) = univ from filter_true_of_mem fun x _ => blank _] at eq
  obtain ⟨g,h,fix⟩ := full_grade root i adm eq
  have leg : Labelled D (m ∘ g) := by rw [h.table_eq]; exact labelled_enum legal g
  have stable := no_loss adm tie leg (fun x => (congrArg m (fix x)).trans (root.label x))
  have stay := stable (fun j _ live => Or.inl (Finset.Subset.antisymm
    (by rw [all]; exact subset_univ _) (fun x hx => mem_trace.mpr ⟨mem_univ _,live x hx⟩)))
  exact ⟨g,h.relabel (fun x => (stay x (by rw [all]; exact mem_univ _)).trans (blank x).symm),fix⟩


/-- A cut as a labelling with a specified initial set of available rounds. -/
structure Cut (s : System X) (m : X → Mark J) (S : Set J) : Prop where
  legal : ∀ j, s.Lawful (start m j) (fun x => time j (m x))
  active : ∀ j ∈ S, s.Active (start m j)
  hit : ∀ j ∈ S, ∃ x k, m x = some (j,k)
  below : ∀ x j k, m x = some (j,k) → j ∈ S
  initial : IsLowerSet S

theorem Cut.read (h : Cut s m S) {j} (hj : j ∈ S) :
    Set.EqOn (fun x => time j (m x)) (s.b (start m j)) (start m j) := by
  obtain ⟨x,k,hx⟩ := h.hit j hj
  apply s.unique (h.legal j) (h.active j hj).1 (x := x)
  · simp [start,hx,present]
  · simp [time,hx]

theorem prior {i j : J} (lt : i < j) (z : Mark J) :
    (present i (stop j z) ↔ present i z) ∧ time i (stop j z) = time i z := by
  rcases z with _ | ⟨k,d⟩
  · exact ⟨Iff.rfl,rfl⟩
  by_cases e : k < j
  · simp [stop,e]
  · have ik := lt.trans_le (le_of_not_gt e)
    simp [stop,e,present,time,ik.le,ik.ne']

theorem late {i j : J} (le : j ≤ i) (z : Mark J) : time i (stop j z) = ⊤ := by
  rcases z with _ | ⟨k,d⟩
  · rfl
  by_cases e : k < j
  · simp [stop,e,time,(e.trans_le le).ne]
  · simp [stop,e,time]

theorem Cut.earlier (h : Cut s m S) {j} (hj : j ∈ S) :
    Cut s (stop j ∘ m) (Set.Iio j) := by
  have eq (i) (lt : i < j) : start (stop j ∘ m) i = start m i :=
    Set.ext fun x => (prior lt (m x)).1
  constructor
  · intro i
    rcases lt_or_ge i j with lt | le
    · rw [eq i lt,show (fun x => time i ((stop j ∘ m) x)) = fun x => time i (m x) from
        funext fun x => (prior lt _).2]
      exact h.legal i
    · intro B _
      let U := trace (start (stop j ∘ m) i) B
      have full (t : ℕ) : cut U (fun x => time i ((stop j ∘ m) x)) t = U :=
        filter_true_of_mem fun x _ => (late le (m x)).ge.trans' le_top
      refine ⟨fun _ _ => full _,?_,.inr (fun _ _ => full _),?_,?_⟩
      · intro t; rw [full,full]
      · rw [full]; exact Change.refl _
      · intro t _; rw [full,full]; exact Change.refl _
  · intro i lt
    rw [eq i lt]; exact h.active i (h.initial (le_of_lt lt) hj)
  · intro i lt
    obtain ⟨x,d,e⟩ := h.hit i (h.initial (le_of_lt lt) hj)
    exact ⟨x,d,by rw [Function.comp_apply,e,stop,ite_eq_left (show i < j from lt)]⟩
  · intro x i k e
    exact stop_below j (fun _ : Fin 1 => m x) 0 i k e
  · exact fun _ _ le lt => le.trans_lt lt

theorem erase_legal (adm : Admissible D) (leg : Labelled D w) (j : J) :
    Labelled D (stop j ∘ w) := by
  apply of_whole adm.laws
  intro i
  rcases lt_or_ge i j with lt | le
  · have eq : start (stop j ∘ w) i = start w i := Set.ext fun x => (prior lt _).1
    have tm : times (stop j ∘ w) i = times w i := funext fun x => (prior lt _).2
    unfold seq mask
    rw [eq,tm]
    exact leg i univ adm.laws.whole
  · have full (t) : seq (stop j ∘ w) i t = mask (stop j ∘ w) i :=
      filter_true_of_mem fun x _ => (late le (w x)).ge.trans' le_top
    refine ⟨fun _ _ => full _,?_,.inr (fun _ _ => full _),?_,?_⟩
    · intro t; rw [full,full]
    · rw [full]; exact Change.refl _
    · intro t _; rw [full,full]; exact Change.refl _

omit [LinearOrder J] in
theorem map_last (h : Realizes s m A v f) :
    (last v).map f = trace {x | m x = none} (univ.map f) := by
  ext x
  rw [mem_trace]
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact ⟨(mem_map' _).mpr (mem_univ _),(h.label i).trans (mem_filter.mp hi).2⟩
  · rintro ⟨hx,eq⟩
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (mem_map' _).mpr (mem_filter.mpr ⟨mem_univ _,(h.label i).symm.trans eq⟩)

omit [LinearOrder J] in
theorem grade_last (h : Realizes s m A v f) :
    A.grade (last v) = s.data.grade (trace {x | m x = none} (univ.map f)) := by
  rw [← map_last h,h.grade]

end Copy

end VCSimpler.FO.Unsigned.System.LinearLabels
