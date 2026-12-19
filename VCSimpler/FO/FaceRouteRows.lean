module

public import VCSimpler.FO.FaceRouteData

/-! # Reading the rows of a finite face after embedding the seed -/

@[expose] public section
namespace VCSimpler.FO.FacePool.Levels
open Finset Unsigned Auxiliary Auxiliary.Survival FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section

variable {G X M : Type} [DecidableEq G] [DecidableEq X] {F : FaceFamily G X}
  {e : G ↪ (ℕ → Fin 2)} {L : Levels F e} [lang.Structure (Base G)]
  [lang.Structure M] [DecidableEq M]
  (f : Base G ↪[lang] M) (h : L.Placed) (l : Laws M)

include h l

omit [DecidableEq M] in
private theorem carried_row_at {n : ℕ} [NeZero n] (c : Family n (width n) (Vert G n))
    (i j : ℕ) :
    Row n (fun r => atVertex f n ∘ c r) (l.order.value i) (l.order.value j) ↔
      L.Entry n (fun r => univ.image (c r)) i j := by
  let a : Family n (width n) (Base G) := fun r => put G n ∘ c r
  have packed : UnsignedCode.ForRule.pack .factorial (fun r => f ∘ a r)
      (f (th G i)) (f (th G j)) = f ∘ UnsignedCode.ForRule.pack .factorial a (th G i) (th G j) := by
    funext k
    cases k using Fin.addCases with
    | left k => simp [UnsignedCode.ForRule.pack, Function.uncurry]
    | right k => by_cases hk : k = 0 <;> simp [UnsignedCode.ForRule.pack, hk]
  rw [← sent_value f h l i, ← sent_value f h l j]
  change Row n (fun r => f ∘ a r) (f (th G i)) (f (th G j)) ↔ _
  rw [Row, packed, f.map_rel]
  change Row n a (th G i) (th G j) ↔ _
  rw [h.row]
  constructor
  · rintro ⟨d, u, v, eq, hi, hj, entry⟩
    have cd : c = d := funext fun r => funext fun k =>
      (put G n).injective (congrFun (congrFun eq r) k)
    rwa [cd, th_inj hi, th_inj hj]
  exact fun entry => ⟨c, i, j, rfl, rfl, rfl, entry⟩

/-- One threshold works for every list of points in the face, every enumeration
of their carried edges and all possible outputs in the ambient structure. -/
theorem carried_read (s : Finset G) :
    ∃ N, ∀ n ≥ N, ∀ [NeZero n] (b : Fin n → Fin (F.size s)) (a : Family n (width n) M),
      (∀ r, univ.image (a r) = carried f L n (F.pos s (b r))) → ∀ u v,
        Row n a u v ↔ u = l.order.value ((F.block s).grade (TableCode.mask b)) ∧
          v = l.order.value ((F.block s).row (TableCode.mask b) (b 0)) := by
  obtain ⟨N, late⟩ := L.eventually_face_entries s
  refine ⟨N, ?_⟩
  intro n hn nz b a ha u v
  have pre (r : Fin n) (k : Fin (width n)) : ∃ w, atVertex f n w = a r k := by
    have mem : a r k ∈ carried f L n (F.pos s (b r)) := by
      rw [← ha r]
      exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨w, _, eq⟩ := mem_map.mp mem
    exact ⟨w, eq⟩
  choose c hc using pre
  have rep : (fun r => atVertex f n ∘ c r) = a := funext fun r => funext (hc r)
  have images : (fun r => univ.image (c r)) = fun r => L.supportAt n (F.pos s (b r)) := by
    funext r
    apply map_injective (atVertex f n)
    rw [map_eq_image, image_image, show atVertex f n ∘ c r = a r from funext (hc r)]
    exact ha r
  have read (i j : ℕ) :
      Row n a (l.order.value i) (l.order.value j) ↔
        i = (F.block s).grade (TableCode.mask b) ∧
        j = (F.block s).row (TableCode.mask b) (b 0) := by
    rw [← rep, carried_row_at f h l c i j, images]
    exact (late n hn).2 b i j
  constructor
  · intro row
    obtain ⟨_, _, ⟨i, _, _, hi⟩, ⟨j, _, _, hj⟩⟩ := l.typing n a u v row
    obtain rfl := (l.order.threshold_iff i u).mp hi
    obtain rfl := (l.order.threshold_iff j v).mp hj
    obtain ⟨grade, entry⟩ := (read i j).mp row
    exact ⟨congrArg l.order.value grade, congrArg l.order.value entry⟩
  · rintro ⟨rfl, rfl⟩
    exact (read _ _).mpr ⟨rfl, rfl⟩

end
end VCSimpler.FO.FacePool.Levels
