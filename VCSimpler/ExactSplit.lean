module

public import VCSimpler.FirstBase

/-! # Exact first disagreement of a closed donor over its root -/

@[expose] public section

namespace VCSimpler.Reading

open Chart Coding TauCeti

variable {M : Type*} [chartLanguage.Structure M] {l : M → Stamp}
  {μ β : Ordinal.{0}} {m n : ℕ} {D : Chart (Fin m) μ} {x : Fin m → M}
  {f : Fin n ↪ Fin m}

/-- After all stamps are visible, a match fixing a minimal root extension
can never split. The competing tuple is arbitrary. -/
theorem rigid_after (r : Receiver μ l) (occ : Occurs l D x) (hb : β < μ)
    (vis : ∀ i, (D.label i).project β = D.label i) (fixed : D.Fixed f)
    {y : Fin m → M} (root : y ∘ f = x ∘ f)
    (small : BFEquiv (L := chartLanguage) β m x y) :
    BFEquiv (L := chartLanguage) μ m x y := by
  have v := receiver_project r hb.le
  have matchY := (depth_iff v v (C := D.project β hb.le)
    (a := x) ⟨occ.1,fun i => congrArg (Stamp.project β) (occ.2 i)⟩).mp small
  let U := r.1.namedChart D.base y matchY.1
  have eq (i) : (U.label i).project β = D.label i := (matchY.2 i).trans (vis i)
  have start : startingMask U.label β = finalTop D.label := by
    rw [← U.top_after_projection hb.le]
    exact congrArg finalTop (funext eq)
  have thin : D.tables.Thin (finalTop U.label) (finalTop D.label) :=
    start ▸ U.final_thin_start hb
  have tops := fixed _ thin (by
    ext i
    simp only [Finset.mem_inter,mem_finalTop,and_congr_left_iff]
    intro hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    change l ((y ∘ f) j) = none ↔ _
    rw [root,Function.comp_apply,occ.2])
  refine (depth_iff r r occ).mpr ⟨matchY.1,fun i => ?_⟩
  change U.label i = D.label i
  cases he : D.label i with
  | none => exact mem_finalTop.mp (tops.symm ▸ mem_finalTop.mpr he)
  | some w => exact Stamp.eq_of_project_some ((eq i).trans he)

/-- At *each* chosen cut after visibility, the replacement is a minimal
donor, obtainable over the same root. Only one extra block is used. -/
theorem exact_split (r : Receiver μ l) (occ : Occurs l D x)
    {A : Chart (Fin n) μ} (emb : A.Embeds D f) (hb : β < μ)
    (vis : ∀ i, (D.label i).project β = D.label i) :
    ¬ D.Fixed f ↔ ∃ (E : Chart (Fin m) μ) (y : Fin m → M),
      E.base = D.base ∧ E.Fixed f ∧ Occurs l E y ∧ y ∘ f = x ∘ f ∧
      BFEquiv (L := chartLanguage) β m x y ∧
      ¬BFEquiv (L := chartLanguage) (Order.succ β) m x y := by
  constructor
  · intro free
    let L := D.project β hb.le
    obtain ⟨B,ht,hp,hr,hm,_⟩ := Context.delay L (carrier f)
    let E := B.promote (Order.succ_le_of_lt hb)
    have base : E.base = D.base := Subtype.ext ht
    have fixed : E.Fixed f := hm
    have fits : A.base.Fits E.base f := base.symm ▸ emb.fits
    have labels (i) : A.label i = E.label (f i) := by
      have h := hr (f i) (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      exact (emb.label i).trans (h.trans (vis _)).symm
    have oa : Occurs l A (x ∘ f) :=
      ⟨((diagram_of_names r.1 occ.1).2 _ _ _).mpr emb.fits,
        fun i => (occ.2 (f i)).trans (emb.label i).symm⟩
    obtain ⟨y,oy,root⟩ := r.one.extend r.1 (fits.embeds_of_labels labels)
      (fun _ => fixed) le_top oa
    refine ⟨E,y,base,fixed,oy,root,?_,?_⟩
    · have v := receiver_project r hb.le
      apply (depth_iff v v (C := L)
        ⟨occ.1,fun i => congrArg (Stamp.project β) (occ.2 i)⟩).mpr
      exact ⟨show Names D.base y from base ▸ oy.1,
        fun i => (congrArg (Stamp.project β) (oy.2 i)).trans (hp i)⟩
    · intro big
      have v := receiver_project r (Order.succ_le_of_lt hb)
      have same : B.label = D.label := by
        funext i
        have e : (l (x i)).project (Order.succ β) = (l (y i)).project (Order.succ β) :=
          stamps_of_depth _ v v big i
        rw [occ.2,oy.2,Stamp.project_of_visible (Order.le_succ β) (vis i)] at e
        exact (B.visible i).symm.trans e.symm
      apply free
      rw [same,ht] at hm
      exact hm
  · rintro ⟨_,y,_,_,_,root,small,diff⟩ fixed
    exact diff ((rigid_after r occ hb vis fixed root small).mono (Order.succ_le_of_lt hb))

end VCSimpler.Reading
