module

public import VCSimpler.FO.UnsignedCopy

/-! # Copying via a prescribed amalgam at an earlier cut -/

@[expose] public section

namespace VCSimpler.FO.Unsigned.System.LinearLabels.Copy

open Finset UnsignedCode Union.Rounds
open scoped Classical

variable {X J : Type} [DecidableEq X] [LinearOrder J] {s : System X}
  {a d n : ℕ} {A : Data (Fin a)} {D : Data (Fin d)} {f : Fin a ↪ X}
  {m : X → Mark J} {S : Set J} {w : Fin d → Mark J} {i : UnsignedCode.Embedding A D}


/-- The precise part of prescribed amalgamation needed for copying.
The old cover embeds, so the new block must receive the very same
final grade. Its right row realizes the prescription on survivors. -/
def Prescribed (J : Type) [LinearOrder J] : Prop :=
  ∀ {S : Set J}, IsLowerSet S →
  ∀ {a c d : ℕ} {A : Data (Fin a)} {C : Data (Fin c)} {D : Data (Fin d)}
    {v : Fin c → Mark J} {w : Fin d → Mark J},
    Admissible C → Labelled C v → Below S v →
    Admissible D → Labelled D w → Below S w →
    ∀ (j : UnsignedCode.Embedding A C) (i : UnsignedCode.Embedding A D),
    (∀ x, v (j x) = w (i x)) → D.grade (last w) < C.grade (last v) →
    ∀ r : Fin d → ℕ, Legal D.part D.grade D.cuts (last w)
      (fun t => (last w).filter fun x => t ≤ r x) →
    (∀ x ∈ last w, r x ≤ C.grade (last v)) →
    (∀ x, w (i x) = none → r (i x) = C.row (last v) (j x)) →
    ((∀ x ∈ last v, C.row (last v) x = C.grade (last v)) →
      ∀ x ∈ last w, r x = C.grade (last v)) →
    ∃ k, ∃ (F : Data (Fin k)) (z : Fin k → Mark J), Admissible F ∧ Labelled F z ∧ Below S z ∧
      ∃ (u : UnsignedCode.Embedding C F) (v' : UnsignedCode.Embedding D F),
        (∀ x, z (u x) = v x) ∧ (∀ x, z (v' x) = w x) ∧ (∀ x, v' (i x) = u (j x)) ∧
        F.grade (last z) = C.grade (last v) ∧ ∀ x ∈ last w, F.row (last z) (v' x) = r x

def Equal (s : System X) (m : X → Mark J) (S : Set J) : Prop :=
  ∀ {a d : ℕ} {A : Data (Fin a)} {D : Data (Fin d)}
    {f : Fin a ↪ X} {w : Fin d → Mark J} (i : UnsignedCode.Embedding A D),
    Admissible D → Labelled D w → Below S w → Realizes s m A (w ∘ i) f →
    Tie i w → Receives s m i f w

def rem (m : X → Mark J) : Set X := {x | m x = none}

noncomputable abbrev live (m : X → Mark J) (U : s.Block) := trace (rem m) U.val

noncomputable abbrev H (m : X → Mark J) (U : s.Block) := s.data.grade (live m U)

/-- Apply the equal-grade copying hypothesis to the completed amalgam.
Retain the cover in the conclusion to recover all truncated entries. -/
theorem place (join : Prescribed J) (ctx : Cut s m S) (ih : Equal s m S)
    (root : Realizes s m A (w ∘ i) f) (adm : Admissible D) (lab : Labelled D w)
    (below : Below S w) (U : s.Block) (sub : univ.map f ⊆ U.val)
    (high : D.grade (last w) < H m U) (r : Fin d → ℕ)
    (leg : Legal D.part D.grade D.cuts (last w) (fun t => (last w).filter fun x => t ≤ r x))
    (bound : ∀ x ∈ last w, r x ≤ H m U)
    (agree : ∀ x, w (i x) = none → r (i x) = s.data.row (live m U) (f x))
    (constant : (∀ x ∈ live m U, s.data.row (live m U) x = H m U) →
      ∀ x ∈ last w, r x = H m U) :
    ∃ (g : Fin d ↪ X) (V : s.Block), Realizes s m D w g ∧ (∀ x, g (i x) = f x) ∧
      U.val ⊆ V.val ∧ univ.map g ⊆ V.val ∧ H m V = H m U ∧
      ∀ x ∈ last w, s.data.row (live m V) (g x) = r x := by
  obtain ⟨e,he⟩ := exists_enum U.val
  have cl : s.data.part (univ.map e) := he.symm ▸ U.property
  let v := m ∘ e
  let C := enumerate s.data e
  have hC : Realizes s m C v e := Realizes.of_enum s m e cl
  have maskEq : (last v).map e = live m U := by rw [map_last hC,he]; rfl
  have grade : C.grade (last v) = H m U := by rw [← hC.grade,maskEq]
  obtain ⟨j,hj⟩ := root.inside (show univ.map f ⊆ univ.map e by rwa [he])
  have labels (x) : v (j x) = w (i x) := (congrArg m (hj x)).trans (root.label x)
  have row (x) : C.row (last v) x = s.data.row (live m U) (e x) := by
    rw [← hC.row,maskEq]
  have all : Below S v := fun x => ctx.below (e x)
  obtain ⟨k,F,z,hF,hz,zb,u,y,zu,zy,comm,gr,rz⟩ :=
    join ctx.initial (s.admitted e cl) (labelled_enum ctx.legal e) all adm lab below j i labels
      (by rwa [grade]) r leg (by rwa [grade]) (by
        intro x hx
        rw [row,hj,agree x hx]) (by
        intro full
        rw [grade]
        apply constant
        intro x hx
        rw [← maskEq] at hx
        obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
        rw [← row,← grade]; exact full a ha)
  have zue : z ∘ u = v := funext zu
  have base : Realizes s m C (z ∘ u) e := zue.symm ▸ hC
  obtain ⟨b,hb,fix⟩ := ih u hF hz zb base (by unfold Tie; rw [zue]; exact gr)
  let V : s.Block := ⟨univ.map b,hb.closed⟩
  have mb : (last z).map b = live m V := map_last hb
  refine ⟨y.toEmbedding.trans b,V,hb.restrict y zy,?_,?_,?_,?_,?_⟩
  · intro x
    exact (congrArg b (comm x)).trans ((fix (j x)).trans (hj x))
  · rw [← he]
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨u a,mem_univ _,fix a⟩
  · rw [← map_map]
    exact map_subset_map.mpr (subset_univ _)
  · unfold H
    rw [← mb,hb.grade,gr,grade]
  · intro x hx
    rw [← mb]
    exact (hb.row _ _).trans (rz x hx)

theorem mem_mask {j : J} {x : Fin d} : x ∈ mask w j ↔ present j (w x) := by
  simp [mask,start]

omit [LinearOrder J] in
theorem mem_last {x : Fin d} : x ∈ last w ↔ w x = none := by
  simp [last]

/-- The forced cap in the larger copy determines the last round. Positions
reaching the cap are precisely the requested remainder. -/
theorem rebuild {z : Fin d → Mark J} (adm : Admissible D) (leg : Labelled D z)
    (tie : Tie i w) (root : ∀ x, z (i x) = w (i x)) {j : J} {K : ℕ}
    (maximal : ∀ x b d, w x = some (b,d) → b ≤ j)
    (small : ∀ x d, w x = some (j,d) → d.val < K)
    (gr : D.grade (mask w j) ≤ K)
    (clip : ∀ x, stop j (z x) = stop j (w x))
    (cap : ∀ x ∈ mask w j, min (time j (z x)) (K : ℕ∞) = min (time j (w x)) K) :
    z = w := by
  have same : mask z j = mask w j := by
    ext x
    rw [mem_mask,mem_mask,← stop_none,← stop_none,clip]
  have known (x b d) (e : w x = some (b,d)) : z x = some (b,d) := by
    rcases (maximal x b d e).eq_or_lt with rfl | lt
    · have hx : x ∈ mask w b := mem_mask.mpr (by simp [e,present])
      have low := ENat.natCast_lt_natCast.mpr (small x d e)
      have eq := cap x hx
      rw [e,show time b (some (b,d)) = (d.val : ℕ∞) by simp [time],min_eq_left low.le] at eq
      have fin : time b (z x) = d.val :=
        ((min_eq_iff.mp eq).resolve_right (fun h => low.ne h.1.symm)).1
      cases hz : z x with
      | none => simp [hz,time] at fin
      | some u =>
        obtain ⟨a,r⟩ := u
        by_cases h : a = b
        · subst a
          have rd : r.val = d.val := by simpa [hz,time] using fin
          rw [show r = d from Subtype.ext rd]
        · simp [hz,time,h] at fin
    · have eq := clip x
      rw [e] at eq
      cases hz : z x with
      | none => simp [hz,stop,lt] at eq
      | some u =>
        obtain ⟨a,r⟩ := u
        by_cases la : a < j
        · simpa [hz,stop,lt,la] using eq
        · simp [hz,stop,lt,la] at eq
  have endEq : seq z j K = last w := by
    ext x
    rw [seq,cut,Tables.mem_threshold,same,mem_last]
    constructor
    · rintro ⟨hx,le⟩
      cases e : w x with
      | none => rfl
      | some u =>
        obtain ⟨b,d⟩ := u
        have jb := mem_mask.mp hx
        rw [e] at jb
        have eq := le_antisymm (maximal x b d e) (show j ≤ b from jb)
        subst b
        have h := known x j d e
        simp [times,h,time,(small x d e).not_ge] at le
    · intro e
      have hx : x ∈ mask w j := mem_mask.mpr (by simp [e,present])
      refine ⟨hx,min_eq_right_iff.mp ?_⟩
      rw [show times z j x = time j (z x) from rfl,cap x hx,e]
      simp [time]
  have stable := no_loss adm tie leg root
  have rest : ∀ x ∈ last w, z x = none := by
    apply stable
    rintro b ⟨x,hx,d,e⟩ live
    have jb := clip x
    rw [e,mem_last.mp hx] at jb
    have le : j ≤ b := by simpa [stop] using jb
    rcases le.eq_or_lt with rfl | lt
    · exact .inr ⟨K,by rwa [same],endEq⟩
    left
    ext y
    rw [mem_mask]
    refine ⟨?_,live y⟩
    intro hy
    apply mem_last.mpr
    cases ey : w y with
    | none => rfl
    | some u =>
      obtain ⟨a,r⟩ := u
      rw [known y a r ey] at hy
      exact ((maximal y a r ey).trans_lt lt).not_ge (show b ≤ a from hy) |>.elim
  funext x
  cases e : w x with
  | none => exact rest x (mem_last.mpr e)
  | some u => exact known x u.1 u.2 e

/-- Numeric truncation of a legal time assignment. -/
theorem truncate {B : Finset (Fin d)} {t : Fin d → ℕ∞} {K : ℕ}
    (leg : Legal D.part D.grade D.cuts B (cut B t)) (le : D.grade B ≤ K) :
    ∃ r : Fin d → ℕ, Legal D.part D.grade D.cuts B (fun k => B.filter fun x => k ≤ r x) ∧
      (∀ x ∈ B, r x ≤ K) ∧ ∀ x, (r x : ℕ∞) = min (t x) K := by
  let r := fun x => (min (t x) (K : ℕ∞)).toNat
  have eq (x) : (r x : ℕ∞) = min (t x) K :=
    ENat.natCast_toNat ((min_le_right _ _).trans_lt (ENat.natCast_lt_top _)).ne
  have bound (x) := ENat.natCast_le_natCast.mp ((eq x).le.trans (min_le_right _ _))
  refine ⟨r,?_,fun x _ => bound x,eq⟩
  have e : (fun k => B.filter fun x => k ≤ r x) = fun k => if k ≤ K then cut B t k else ∅ := by
    funext k
    split
    · rename_i hk
      ext x
      rw [mem_filter,← ENat.natCast_le_natCast,eq,cut,Tables.mem_threshold,le_min_iff]
      simp [hk]
    · rename_i hk
      exact eq_empty_iff_forall_notMem.mpr fun x hx => hk ((mem_filter.mp hx).2.trans (bound x))
  rw [e]
  exact leg.truncate D.grade_zero_iff le

omit [DecidableEq X] in
theorem rem_stop (m : X → Mark J) (j : J) : rem (stop j ∘ m) = start m j :=
  Set.ext fun x => stop_none j (m x)

theorem trigger (ctx : Cut s m S) {j : J} (hj : j ∈ S) (R : s.Block) (n : ℕ) :
    ∃ U : s.Block, R ≤ U ∧ n < H (stop j ∘ m) U ∧
      (¬ ∀ x ∈ live (stop j ∘ m) U, s.data.row (live (stop j ∘ m) U) x = H (stop j ∘ m) U) ∧
      ∀ V : s.Block, U ≤ V → H (stop j ∘ m) V = H (stop j ∘ m) U →
        ∀ x ∈ live (stop j ∘ m) V,
          (s.data.row (live (stop j ∘ m) V) x : ℕ∞) =
            min (time j (m x)) (H (stop j ∘ m) U : ℕ∞) := by
  unfold H live
  rw [rem_stop]
  obtain ⟨high,x,hx,fin⟩ := ctx.active j hj
  obtain ⟨a,xa⟩ := s.covered hx
  let c := s.round (start m j)
  obtain ⟨U,ru,xu,big,low,force⟩ :=
    c.trigger_cover ((s.K_eq_top_iff _).mp high) R n xa fin
  refine ⟨U,ru,big,?_,?_⟩
  · intro all
    have eq : c.entry (c.points U) x = (c.H U : ℕ∞) := congrArg Nat.cast (all x xu)
    rw [force U xu le_rfl x xu,min_eq_left low.le] at eq
    exact low.ne eq
  · intro V uv same x hx
    have eq : c.H V = c.H U := same
    have read : time j (m x) = c.b x := ctx.read hj (mem_trace.mp hx).2
    change c.entry (c.points V) x = min _ (c.H U : ℕ∞)
    rw [force V (c.grows uv xu) eq.ge x hx,eq,read]

theorem step (join : Prescribed J) (ctx : Cut s m S) {j : J} (hj : j ∈ S)
    (ih : Equal s (stop j ∘ m) (Set.Iio j))
    (adm : Admissible D) (lab : Labelled D w)
    (maximal : ∀ x b d, w x = some (b,d) → b ≤ j)
    (root : Realizes s m A (w ∘ i) f) (tie : Tie i w) : Receives s m i f w := by
  let w' := stop j ∘ w
  let m' := stop j ∘ m
  let R : s.Block := ⟨univ.map f,root.closed⟩
  let N := univ.sup (fun x => (time j (w x)).toNat)
  obtain ⟨U,ru,big,nonconst,force⟩ := trigger ctx hj R (max (D.grade (mask w j)) N)
  let K := H m' U
  have high : D.grade (mask w j) < K := (le_max_left ..).trans_lt big
  have small (x) (d : ℕ+) (e : w x = some (j,d)) : d.val < K := by
    have le : (time j (w x)).toNat ≤ N := le_sup (f := fun x => (time j (w x)).toNat) (mem_univ x)
    simp [e,time] at le
    exact le.trans_lt ((le_max_right ..).trans_lt big)
  have cut : Legal D.part D.grade D.cuts (mask w j) (seq w j) := lab j univ adm.laws.whole
  obtain ⟨r,legal,bound,cap⟩ := truncate cut high.le
  have eq : last w' = mask w j := last_stop j w
  have priorRoot : Realizes s m' A (w' ∘ i) f :=
    root.relabel fun x => congrArg (stop j) (root.label x)
  have agree (x) (hx : w' (i x) = none) : r (i x) = s.data.row (live m' U) (f x) := by
    have mem : f x ∈ live m' U :=
      mem_trace.mpr ⟨ru (mem_map.mpr ⟨x,mem_univ _,rfl⟩),(priorRoot.label x).trans hx⟩
    apply (Nat.cast_injective (R := ℕ∞))
    rw [cap,force U le_rfl rfl _ mem,root.label]
    rfl
  obtain ⟨g,V,gv,fix,uv,sub,grade,row⟩ := place join (ctx.earlier hj) ih priorRoot adm
    (erase_legal adm lab j) (stop_below j w) U ru (by rw [eq]; exact high) r
    (by rw [eq]; exact legal) (by rw [eq]; exact bound) agree (fun all => (nonconst all).elim)
  have actual : Labelled D (m ∘ g) := by rw [gv.table_eq]; exact labelled_enum ctx.legal g
  have copy : m ∘ g = w := by
    refine rebuild adm actual tie (fun x => (congrArg m (fix x)).trans (root.label x))
      maximal small high.le gv.label ?_
    intro x hx
    have hx' : x ∈ last w' := eq.symm ▸ hx
    have mem : g x ∈ live m' V :=
      mem_trace.mpr ⟨sub (mem_map.mpr ⟨x,mem_univ _,rfl⟩),(gv.label x).trans (mem_last.mp hx')⟩
    exact (force V uv grade _ mem).symm.trans ((congrArg Nat.cast (row x hx')).trans (cap x))
  exact ⟨g,gv.relabel (congrFun copy),fix⟩

/-- Descend through the last requested round. The smaller cut can have
many new occupied rounds from the cover, so induction is on the order. -/
theorem by_last [Infinite X] (join : Prescribed J) (ctx : Cut s m S)
    (ih : ∀ j ∈ S, Equal s (stop j ∘ m) (Set.Iio j)) : Equal s m S := by
  intro a d A D f w i adm lab below root tie
  let U := univ.biUnion fun x => ((w x).toFinset.image Prod.fst)
  have hit {x b k} (e : w x = some (b,k)) : b ∈ U :=
    mem_biUnion.mpr ⟨x,mem_univ _,by simp [e]⟩
  rcases eq_empty_or_nonempty U with emp | ne
  · apply base ctx.legal i adm root tie
    intro x
    cases e : w x with
    | none => rfl
    | some z => exact (notMem_empty _ (emp ▸ hit e)).elim
  · let j := U.max' ne
    obtain ⟨x,_,mem⟩ := mem_biUnion.mp (show j ∈ U from max'_mem _ _)
    obtain ⟨⟨b,k⟩,h,eq⟩ := mem_image.mp mem
    change b = j at eq
    subst b
    have hj := below x j k (by simpa using h)
    exact step join ctx hj (ih j hj) adm lab (fun _ _ _ e => le_max' _ _ (hit e)) root tie

theorem equal [Infinite X] [WellFoundedLT J] (join : Prescribed J) (ctx : Cut s m S) :
    Equal s m S := by
  apply by_last join ctx
  intro j
  induction j using (show WellFounded ((· < ·) : J → J → Prop) from wellFounded_lt).induction with
  | h j ih =>
    intro hj
    apply by_last join (ctx.earlier hj)
    intro i lt
    change i < j at lt
    have eq : stop i ∘ stop j ∘ m = stop i ∘ m := funext fun _ => stop_stop lt _
    rw [eq]
    exact @ih i lt (ctx.initial (le_of_lt lt) hj)

end VCSimpler.FO.Unsigned.System.LinearLabels.Copy
