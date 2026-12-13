module

public import VCSimpler.Intervals

/-! # Failure of amalgamation at every positive finite color bound

Use the same interval donor twice. The root embeddings read its initial
interval in opposite directions. The common root has two settled endpoints.
The new top point has the color of the first endpoint in the donor.
Only equality of colors is respected by embeddings.
-/

@[expose] public section

namespace VCSimpler.ColorFork

open Intervals

variable (n : ℕ) {ξ : Ordinal.{0}} (pos : 0 < ξ)

def live (i : Fin (n+3)) := i.val ≠ 0 ∧ i.val ≠ n+1
def core (i : Fin (n+2)) := i.val ≠ 0 ∧ i.val ≠ n+1

instance : DecidablePred (live n) := fun i => by unfold live; infer_instance
instance : DecidablePred (core n) := fun i => by unfold core; infer_instance

noncomputable abbrev root := chart pos (core n)
noncomputable abbrev donor := chart pos (live n)

def paint (i : Fin (n+3)) := if i.val = n+2 then 0 else i.val
def left : Fin (n+2) ↪ Fin (n+3) := Fin.castSuccEmb
def right : Fin (n+2) ↪ Fin (n+3) := Fin.revPerm.toEmbedding.trans (left n)

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def Copy (A : Chart X ξ) (c : X → ℕ) (B : Chart Y ξ) (d : Y → ℕ) (f : X ↪ Y) :=
  A.Embeds B f ∧ ∀ x y, d (f x) = d (f y) ↔ c x = c y

private theorem closed_map (f : Fin (n+2) ↪ Fin (n+3))
    (val : ∀ i, (f i).val = i.val ∨ (f i).val = n+1-i.val)
    (ord : StrictMono f ∨ StrictAnti f) (s : Finset (Fin (n+2))) :
    Interval s ↔ Interval (s.map f) := by
  have range : ∀ x : Fin (n+3), x.val < n+2 → ∃ i, f i = x := by
    let g : Fin (n+2) → Fin (n+2) := fun i => ⟨(f i).val,by have := val i; omega⟩
    have inj : Function.Injective g := fun i j eq => f.injective (Fin.ext (congrArg (@Fin.val (n+2)) eq))
    intro x hx
    obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj ⟨x,hx⟩
    exact ⟨i,Fin.ext (congrArg (@Fin.val (n+2)) hi)⟩
  constructor
  · intro h a b x ha hb ax xb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨k,rfl⟩ := range x (by have := val j; omega)
    apply Finset.mem_map.mpr
    refine ⟨k,?_,rfl⟩
    rcases ord with inc | dec
    · exact h hi hj (inc.le_iff_le.mp ax) (inc.le_iff_le.mp xb)
    · exact h hj hi (dec.le_iff_ge.mp xb) (dec.le_iff_ge.mp ax)
  · intro h i j k hi hj ik kj
    apply (Finset.mem_map' f).mp
    have a := Finset.mem_map_of_mem f hi
    have b := Finset.mem_map_of_mem f hj
    rcases ord with inc | dec
    · exact h a b (inc.monotone ik) (inc.monotone kj)
    · exact h b a (dec.antitone kj) (dec.antitone ik)

private theorem copy (f : Fin (n+2) ↪ Fin (n+3))
    (val : ∀ i, (f i).val = i.val ∨ (f i).val = n+1-i.val)
    (ord : StrictMono f ∨ StrictAnti f) :
    Copy (root n pos) Fin.val (donor n pos) (paint n) f := by
  refine ⟨⟨closed_map n f val ord,?_,?_,?_⟩,?_⟩
  · intro S T
    exact Finset.map_subset_map.symm
  · intro S x hx
    change (tables _).row S x = (tables _).row (S.map f) (f x)
    simp [tables,hx]
  · intro x
    have e : core n x ↔ live n (f x) := by unfold core live; have := val x; omega
    simp only [root,donor,chart,e]
  · intro x y
    have hx : (f x).val ≠ n+2 := by have := val x; omega
    have hy : (f y).val ≠ n+2 := by have := val y; omega
    simp [paint,hx,hy,Fin.val_inj]

theorem root_left : Copy (root n pos) Fin.val (donor n pos) (paint n) (left n) :=
  copy n pos _ (fun _ => .inl rfl) (.inl fun _ _ h => h)

theorem root_right : Copy (root n pos) Fin.val (donor n pos) (paint n) (right n) := by
  apply copy n pos
  · intro i
    exact .inr (by change i.rev.val = _; rw [Fin.val_rev]; omega)
  · right
    intro i j h
    change j.rev < i.rev
    simpa using h

noncomputable def support (C : Chart X ξ) (c : X → ℕ) := (finalTop C.label).image c

theorem active (i : Fin (n+3)) : i ∈ finalTop (donor n pos).label ↔ live n i := by
  simp [donor,chart,finalTop]

theorem count : (finalTop (donor n pos).label).card = n+1 := by
  let a : Fin (n+3) := ⟨n+1,by omega⟩
  have eq : finalTop (donor n pos).label = (Finset.univ.erase (0 : Fin (n+3))).erase a := by
    ext i
    rw [active]
    simp only [Finset.mem_erase,Finset.mem_univ,and_true,live,ne_eq,← Fin.val_inj]
    exact and_comm
  have ha : a ∈ Finset.univ.erase (0 : Fin (n+3)) := by simp [a,Fin.ext_iff]
  rw [eq,Finset.card_erase_of_mem ha,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin]
  omega

theorem distinct : Set.InjOn (paint n) (↑(finalTop (donor n pos).label) : Set (Fin (n+3))) := by
  intro i hi j hj e
  have a := (active n pos i).mp hi
  have b := (active n pos j).mp hj
  unfold live at a b
  unfold paint at e
  apply Fin.ext
  split_ifs at e <;> omega

theorem budget : (support (donor n pos) (paint n)).card = n+1 := by
  rw [support,Finset.card_image_of_injOn (distinct n pos),count]

theorem grade_one : (donor n pos).tables.grade (finalTop (donor n pos).label) = 1 :=
  grade (Finset.card_pos.mp (by rw [count]; omega))

/-- Both maps may have any overlap. Their images still force at least one
more surviving color than the common budget. -/
theorem overflow {B : Chart X ξ} {c : X → ℕ} {f g : Fin (n+3) ↪ X}
    (l : Copy (donor n pos) (paint n) B c f)
    (r : Copy (donor n pos) (paint n) B c g)
    (over : ∀ i, f (left n i) = g (right n i)) :
    n+1 < (support B c).card := by
  let S := finalTop (donor n pos).label
  let z := Fin.last (n+2)
  have hz : z ∈ S := (active n pos z).mpr (by simp [live,z])
  have top {u : Fin (n+3) ↪ X} (h : Copy (donor n pos) (paint n) B c u)
      {i : Fin (n+3)} (hi : i ∈ S) : u i ∈ finalTop B.label :=
    mem_finalTop.mpr ((h.1.label i).symm.trans (mem_finalTop.mp hi))
  have sub : S.image (c ∘ f) ⊆ support B c := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨f i,top l hi,rfl⟩
  have inj : Set.InjOn (c ∘ f) (↑S : Set (Fin (n+3))) :=
    fun i hi j hj e => distinct n pos hi hj ((l.2 i j).mp e)
  have sz : (S.image (c ∘ f)).card = n+1 :=
    (Finset.card_image_of_injOn inj).trans (count n pos)
  rw [← sz]
  apply Finset.card_lt_card
  refine ⟨sub,?_⟩
  intro rev
  obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (rev
    (Finset.mem_image.mpr ⟨g z,top r hz,rfl⟩ : c (g z) ∈ support B c))
  let j := Fin.last (n+1)
  have same : c (g z) = c (g (right n j)) := by
    apply (r.2 _ _).mpr
    change paint n z = paint n (Fin.castSucc j.rev)
    simp [paint,j,z]
  rw [← over] at same
  have bad := (l.2 _ _).mp (e.trans same)
  have a := (active n pos i).mp hi
  unfold live at a
  change paint n i = paint n (Fin.castSucc j) at bad
  simp [paint,j] at bad
  split_ifs at bad
  omega

/-- At each positive stage and each positive budget the span consists of
legal colored charts, but it has no amalgam of that budget on any finite carrier. -/
theorem no_amalgam :
    (root n pos).tables.ColorLaw Fin.val ∧
    (donor n pos).tables.ColorLaw (paint n) ∧
    Copy (root n pos) Fin.val (donor n pos) (paint n) (left n) ∧
    Copy (root n pos) Fin.val (donor n pos) (paint n) (right n) ∧
    (donor n pos).tables.grade (finalTop (donor n pos).label) = 1 ∧
    (support (donor n pos) (paint n)).card = n+1 ∧
    ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (B : Chart Y ξ) (c : Y → ℕ),
      (support B c).card ≤ n+1 →
      ¬ ∃ f g, Copy (donor n pos) (paint n) B c f ∧ Copy (donor n pos) (paint n) B c g ∧
        ∀ i, f (left n i) = g (right n i) := by
  refine ⟨colors _,colors _,root_left n pos,root_right n pos,grade_one n pos,budget n pos,?_⟩
  rintro Y _ _ B c bound ⟨_,_,l,r,e⟩
  exact (overflow n pos l r e).not_ge bound

end VCSimpler.ColorFork
