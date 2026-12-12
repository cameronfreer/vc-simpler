module

public import VCSimpler.TowerLift

/-! # Projecting receiving models -/

@[expose] public section

namespace VCSimpler

namespace BaseChart.Fits

variable {n m : ℕ} {a : BaseChart n} {d : BaseChart m} {f : Fin n → Fin m}

theorem grade (h : a.Fits d f) (B : Finset (Fin n)) : d.val.grade (B.image f) = a.val.grade B := by
  unfold Tables.grade
  rw [Finset.sup_image]
  exact Finset.sup_congr rfl (fun x hx => (h.2.2.2 B x hx).symm)

theorem lawful_image (h : a.Fits d f) {B : Finset (Fin n)} {v : Fin m → ℕ∞}
    (law : a.val.Lawful B (v ∘ f)) : d.val.Lawful (B.image f) v := by
  have eq (t : ℕ∞) : Tables.threshold (B.image f) v t = (Tables.threshold B (v ∘ f) t).image f := by
    ext y
    simp only [Tables.mem_threshold, Finset.mem_image,Function.comp_apply]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,le⟩; exact ⟨x,⟨hx,le⟩,rfl⟩
    · rintro ⟨x,⟨hx,le⟩,rfl⟩; exact ⟨⟨x,hx,rfl⟩,le⟩
  refine ⟨?_,?_,?_⟩
  · rcases law.cap with hl | hu
    · apply Or.inl
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      rw [h.grade,← h.2.2.2 B x hx]
      exact hl x hx
    · apply Or.inr
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      rw [h.grade]; exact hu x hx
  · rw [h.grade,eq]; exact (h.2.2.1 ..).mp law.start
  · intro t ht
    rw [h.grade] at ht
    rw [eq,eq]; exact (h.2.2.1 ..).mp (law.step t ht)

end BaseChart.Fits

namespace Reading

open Coding

variable {M : Type*} [chartLanguage.Structure M] {ξ η : Ordinal.{0}} {l : M → Stamp}

/-- The two possible rows of a lower donor, tested only on the old tops
of its root. The other coordinates of the row are unrestricted by the root. -/
def CapTest {n k : ℕ} (D : Chart (Fin (n+k)) η) (q : Fin n → Stamp) : Prop :=
  ∃ e, D.tables.Permitted (finalTop D.label) e ∧
    ∀ i, Fin.castAdd k i ∈ finalTop D.label →
      e (Fin.castAdd k i) = min ((q i).offset η) (D.tables.grade (finalTop D.label) : ℕ∞)

/-- Minimal requests lift through any interval. A compatible cap suffices
for an arbitrary request immediately below a successor. -/
private theorem receive_projected (r : Receiver ξ l) (hη : η ≤ ξ) {n k} {a : BaseChart n}
    {D : Chart (Fin (n+k)) η} (fits : a.Fits D.base (Fin.castAdd k))
    {xs : Fin n → M} (names : Names a xs) (root : ∀ i, (l (xs i)).project η = D.label (Fin.castAdd k i))
    (ready : D.tables.MinimalOver (finalTop D.label) (Finset.univ.image (Fin.castAdd k)) ∨
      ξ = Order.succ η ∧ CapTest D (l ∘ xs)) :
    ∃ ys : Fin k → M, Occurs (fun x => (l x).project η) D (Fin.append xs ys) := by
  let f := Fin.castAdd (n := n) k
  let V := Finset.univ.image f
  let s : Fin (n+k) → Stamp := Fin.append (l ∘ xs) (fun _ => none)
  have left (i : Fin n) : s (f i) = l (xs i) := by simp [s,f]
  have vis (x) : (s x).project ξ = s x := by
    induction x using Fin.addCases with
    | left i => exact left i ▸ r.1.visible (xs i)
    | right i => simp [s,Stamp.project]
  let target : RootLabel D.tables V ξ := {
    label := s, visible := vis, blocks := fun β hb => by
      have eq : startingMask s β ∩ V = (startingMask (l ∘ xs) β).image f := by
        ext x; simp only [Finset.mem_inter,mem_startingMask,V,Finset.mem_image,Finset.mem_univ,true_and]
        constructor
        · rintro ⟨hp,⟨i,rfl⟩⟩; exact ⟨i,by simpa only [Function.comp_apply, ← left] using hp,rfl⟩
        · rintro ⟨i,hp,rfl⟩; exact ⟨(left i).symm ▸ hp,⟨i,rfl⟩⟩
      rw [eq]
      apply fits.lawful_image
      have off : (fun x => (s x).offset β) ∘ f = (fun i => (l (xs i)).offset β) :=
        funext fun i => congrArg (Stamp.offset β) (left i)
      rw [off]; exact r.1.blocks a xs names β hb }
  have closed := (fits.2.1 Finset.univ).mp a.val.univ_closed
  have agree (x) (hx : x ∈ V) : (target.label x).project η = D.label x := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (congrArg (Stamp.project η) (left i)).trans (root i)
  obtain ⟨E,ht,hp,hr,hm⟩ := ready.elim (fun m => RootLabel.extend D closed m hη target agree)
    (fun ⟨eq,e,perm,cap⟩ => by
      subst ξ
      refine RootLabel.extend_one D target closed (.inr ⟨e,perm,?_⟩) agree
      intro x hx
      obtain ⟨top,hx⟩ := Finset.mem_inter.mp hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      simpa only [target,left,Function.comp_apply] using cap i top)
  have base : E.base = D.base := Subtype.ext ht
  obtain ⟨ys,hn,he⟩ := r.2 n a k E (base ▸ fits) hm xs names (fun i =>
    (left i).symm.trans (hr (f i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).symm)
  exact ⟨ys,base ▸ hn,fun i => (congrArg (Stamp.project η) (he i)).trans (hp i)⟩

theorem receiver_project (r : Receiver ξ l) (hη : η ≤ ξ) :
    Receiver η (fun x => (l x).project η) :=
  ⟨lawful_project r.1 hη, fun _ _ _ _ fit m _ names root =>
    receive_projected r hη fit names root (.inl m)⟩

/-- The extension list below a successor is read off from its root offsets.
This also covers nonminimal donors and roots with no surviving points. -/
theorem occurs_iff_cap (r : Receiver (Order.succ η) l) {n k} {a : BaseChart n}
    {D : Chart (Fin (n+k)) η} (fits : a.Fits D.base (Fin.castAdd k))
    {xs : Fin n → M} (names : Names a xs) (root : ∀ i, (l (xs i)).project η = D.label (Fin.castAdd k i)) :
    (∃ ys : Fin k → M, Occurs (fun x => (l x).project η) D (Fin.append xs ys)) ↔ CapTest D (l ∘ xs) := by
  refine ⟨?_,fun cap => receive_projected r (Order.le_succ _) fits names root (.inr ⟨rfl,cap⟩)⟩
  rintro ⟨ys,named,labels⟩
  have law := r.1.blocks D.base _ named η (Order.lt_succ η)
  have start : startingMask (l ∘ Fin.append xs ys) η = finalTop D.label := by
    ext i; simp only [mem_startingMask,mem_finalTop,Function.comp_apply,← Stamp.project_eq_none,labels]
  rw [start] at law
  exact ⟨_,law.cap,fun i _ => by simp only [Fin.append_left,Function.comp_apply]⟩

end Reading
end VCSimpler
