module

public import VCSimpler.FO.FacePathReadout
public import VCSimpler.FO.UnsignedHeight

/-! # The unique system read from the late edge tables

These tests on a proposed system refer only to the edges, the links and
the entries on the path. For a nonempty finite set one can choose any
point to occur first in a sufficiently long padded list. This determines
each of its row entries and its grade.
-/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels
open Finset Unsigned Auxiliary Auxiliary.DisjointBlock Prefix
open scoped Classical
noncomputable section

variable {G X : Type} [DecidableEq G] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} (L : Levels F e) {n : ℕ}

variable [DecidableEq X] [DecidableEq L.Limit]

/-- A representative may start at any level. On each finite set the
closure and table tests must work from some common level onward. -/
def Reads (s : Unsigned.System L.Limit) : Prop :=
  ∀ (r : L.Limit → L.Run), (∀ x, (r x).toLimit = x) →
  ∀ A : Finset L.Limit, ∃ N, ∀ n ≥ N,
    (∀ x ∈ A, (r x).first ≤ n) ∧
    (L.Full n (A.image fun x => (r x).edge n) ↔ s.data.part A) ∧
    ∀ [NeZero n] (b : Fin n → L.Limit), univ.image b = A → ∀ i j,
      L.Entry n (fun k => (r (b k)).edge n) i j ↔
        i = s.data.grade A ∧ j = s.data.row A (b 0)

theorem reads_unique {s t : Unsigned.System L.Limit} (hs : L.Reads s) (ht : L.Reads t) :
    s = t := by
  let r : L.Limit → L.Run := fun x => L.runOf (L.limitEquiv x)
  have rep (x) : (r x).toLimit = x := by
    apply L.limitEquiv.injective
    simp [r]
  have same (A : Finset L.Limit) :
      (s.data.part A ↔ t.data.part A) ∧
      ∀ x ∈ A, s.data.grade A = t.data.grade A ∧ s.data.row A x = t.data.row A x := by
    obtain ⟨m,hm⟩ := hs r rep A
    obtain ⟨k,hk⟩ := ht r rep A
    let n := max m (max k A.card) + 1
    have sz : A.card ≤ n := by unfold n; omega
    obtain ⟨_,p,u⟩ := hm n (by unfold n; omega)
    obtain ⟨_,q,v⟩ := hk n (by unfold n; omega)
    refine ⟨p.symm.trans q,fun x hx => ?_⟩
    obtain ⟨b,hb,eq⟩ := TableCode.exists_list sz hx
    have h := (v b hb _ _).mp ((u b hb _ _).mpr ⟨rfl,rfl⟩)
    rwa [eq] at h
  have parts : s.data.part = t.data.part := funext fun A => propext (same A).1
  have grades : s.data.grade = t.data.grade := by
    funext A
    rcases eq_empty_or_nonempty A with rfl | ⟨x,hx⟩
    · rw [s.data.empty,t.data.empty]
    · exact ((same A).2 x hx).1
  have rows : s.data.row = t.data.row := by
    funext A x
    by_cases hx : x ∈ A
    · exact ((same A).2 x hx).2
    · rw [s.data.outside hx,t.data.outside hx]
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,_,_,_⟩ := s
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,_,_,_⟩ := t
  dsimp only at parts grades rows
  cases parts
  cases grades
  cases rows
  rfl

/-- It suffices that the map sending a run to its original point be
an isomorphism. In particular the tests work for every choice of runs. -/
theorem reads_of_iso {s : Unsigned.System L.Limit}
    (f : Unsigned.System.Iso s F.atlas.system) (hf : ∀ x, f x = L.limitEquiv x) :
    L.Reads s := by
  intro r rep A
  let B := A.map f.toEquiv.toEmbedding
  obtain ⟨N,h⟩ := L.eventually_read B
  refine ⟨max N (A.sup fun x => (r x).first),fun n hn => ?_⟩
  obtain ⟨late,started⟩ := max_le_iff.mp hn
  have le (x) (hx : x ∈ A) : (r x).first ≤ n :=
    (le_sup (f := fun x => (r x).first) hx).trans started
  have eq (x) (hx : x ∈ A) : (r x).edge n = L.supportAt n (f x) := by
    rw [(r x).edge_eq (le x hx),hf,← rep x,L.limitEquiv_toLimit]
    rw [rep]
  obtain ⟨_,_,full,entries⟩ := h n late
  refine ⟨le,?_,?_⟩
  · have img : (A.image fun x => (r x).edge n) = B.image (L.supportAt n) := by
      rw [show B = A.image f.toEquiv.toEmbedding from map_eq_image _ _,image_image]
      exact image_congr eq
    rw [img]
    exact full.trans (f.part A).symm
  · intro nz b hb i j
    have mem (k) : b k ∈ A := hb ▸ mem_image_of_mem _ (mem_univ k)
    let c := f.toEquiv.toEmbedding ∘ b
    have img : univ.image c = B := by rw [show B = A.image f.toEquiv.toEmbedding from
      map_eq_image _ _,← hb,image_image]
    have verts : (fun k => (r (b k)).edge n) = L.supportAt n ∘ c :=
      funext fun k => eq (b k) (mem k)
    have rows := entries c (fun k => img ▸ mem_image_of_mem _ (mem_univ k)) i j
    rw [verts,rows,img]
    exact and_congr (iff_of_eq (congrArg (i = ·) (f.grade A)))
      (iff_of_eq (congrArg (j = ·) (f.row A (b 0))))

end
end VCSimpler.FO.FacePool.Levels
