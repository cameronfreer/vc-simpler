module

public import VCSimpler.TowerLift
public import VCSimpler.OnePoint

/-! # Projecting receiving models -/

@[expose] public section

namespace VCSimpler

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
theorem lift_indexed (hη : η ≤ ξ) {n k} (A : Chart (Fin n) ξ)
    {D : Chart (Fin (n+k)) η} (fits : A.base.Fits D.base (Fin.castAdd k))
    (root : ∀ i, (A.label i).project η = D.label (Fin.castAdd k i))
    (ready : D.tables.MinimalOver (finalTop D.label) (Finset.univ.image (Fin.castAdd k)) ∨
      ξ = Order.succ η ∧ CapTest D A.label) :
    ∃ E : Chart (Fin (n+k)) ξ, E.project η hη = D ∧ A.Embeds E (Fin.castAddEmb k) ∧
      E.tables.MinimalOver (finalTop E.label) (Finset.univ.image (Fin.castAdd k)) := by
  let f := Fin.castAddEmb (n := n) k
  let V := Finset.univ.image (Fin.castAdd (n := n) k)
  let s : Fin (n+k) → Stamp := Fin.append A.label (fun _ => none)
  have left (i : Fin n) : s (Fin.castAdd k i) = A.label i := Fin.append_left ..
  have vis (x) : (s x).project ξ = s x := by
    induction x using Fin.addCases with
    | left i => rw [left,A.visible]
    | right i => simp [s,Stamp.project]
  let target : RootLabel D.tables V ξ := {
    label := s, visible := vis, blocks := fun β hb => by
      have eq : startingMask s β ∩ V = (startingMask A.label β).map f := by
        simpa only [show s ∘ f = A.label from funext left,Finset.map_eq_image]
          using! (Chart.start_map s f β).symm
      rw [eq]
      apply (D.tables.lawful_pullback_iff f fits.closed_image).mp
      change fits.subchart.tables.Lawful _ (fun i => (s (Fin.castAdd k i)).offset β)
      simp only [fits.subchart_tables,left]
      exact A.blocks β hb }
  have closed := (fits.2.1 Finset.univ).mp A.tables.univ_closed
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
      simpa only [target,left] using cap i top)
  have base : E.base = D.base := Subtype.ext ht
  exact ⟨E,Chart.ext_tables_label ht (funext hp),(show A.base.Fits E.base _ from base ▸ fits).embeds_of_labels
    (fun i => (left i).symm.trans (hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).symm),hm⟩

private theorem receive_projected (r : Receiver ξ l) (hη : η ≤ ξ) {n k} {a : BaseChart n}
    {D : Chart (Fin (n+k)) η} (fits : a.Fits D.base (Fin.castAdd k))
    {xs : Fin n → M} (names : Names a xs) (root : ∀ i, (l (xs i)).project η = D.label (Fin.castAdd k i))
    (ready : D.tables.MinimalOver (finalTop D.label) (Finset.univ.image (Fin.castAdd k)) ∨
      ξ = Order.succ η ∧ CapTest D (l ∘ xs)) :
    ∃ ys : Fin k → M, Occurs (fun x => (l x).project η) D (Fin.append xs ys) := by
  obtain ⟨E,rfl,emb,hm⟩ := lift_indexed hη (r.1.namedChart a xs names) (D := D) fits root ready
  obtain ⟨ys,hn,he⟩ := r.2 n a k E emb.fits hm xs names emb.label
  exact ⟨ys,hn,fun i => congrArg (Stamp.project η) (he i)⟩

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
