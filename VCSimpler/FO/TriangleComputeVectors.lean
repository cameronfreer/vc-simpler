module

public import VCSimpler.FO.TriangleComputeData

/-! # Enumerating tip tuples and their center queries -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Frame.Effective

open Primrec

/-- Both tips of each of the first n pairs. -/
def boundedDots (n : ℕ) : List Dot :=
  (List.range n).flatMap fun i => [(i, false), (i, true)]

theorem prim_boundedDots : Primrec boundedDots :=
  list_flatMap list_range (to₂ (list_cons.comp (snd.pair (const false))
    (list_cons.comp (snd.pair (const true)) (const []))))

theorem mem_boundedDots {n : ℕ} {a : Dot} : a ∈ boundedDots n ↔ a.1 < n := by
  rcases a with ⟨i, b⟩
  cases b <;> simp [boundedDots]

/-- All ordered k-tuples of tips from the first n pairs, allowing repetitions. -/
def vectors (n k : ℕ) : List (List Dot) :=
  match k with
  | 0 => [[]]
  | j + 1 => (vectors n j).flatMap fun l => (boundedDots n).map fun a => a :: l

theorem prim_vectors : Primrec₂ vectors := by
  let g := fun (n : ℕ) (p : ℕ × List (List Dot)) =>
    p.2.flatMap fun l => (boundedDots n).map fun a => a :: l
  have hg : Primrec₂ g :=
    to₂ (list_flatMap (snd.comp snd) (to₂
      (list_map (prim_boundedDots.comp (fst.comp fst)) (to₂ (list_cons.comp snd (snd.comp fst))))))
  apply (nat_rec (const [[]]) hg).of_eq
  intro n k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [vectors]
    exact congrArg (fun l => g n (k, l)) ih

theorem mem_vectors {n k : ℕ} {l : List Dot} :
    l ∈ vectors n k ↔ l.length = k ∧ ∀ a ∈ l, a.1 < n := by
  induction k generalizing l with
  | zero => cases l <;> simp [vectors]
  | succ k ih =>
    cases l with
    | nil => simp [vectors]
    | cons a l =>
      simp [vectors, ih, mem_boundedDots, and_assoc, and_left_comm, and_comm]

/-- Center lists for every tip tuple of length at most n. -/
def queries (o : ℕ → ℕ) (n : ℕ) : List (List ℕ) :=
  (List.range (n + 1)).flatMap fun k =>
    (vectors n k).map fun l => l.map (o ∘ Prod.fst)

theorem prim_queries {o : ℕ → ℕ} (ho : Primrec o) : Primrec (queries o) := by
  have hm : Primrec fun l : List Dot => l.map (o ∘ Prod.fst) :=
    list_map Primrec.id (to₂ (ho.comp (fst.comp snd)))
  exact list_flatMap (list_range.comp succ) (to₂
    (list_map (prim_vectors.comp fst snd) (to₂ (hm.comp snd))))

theorem mem_queries {o : ℕ → ℕ} {k n : ℕ} (hk : k ≤ n) (a : Fin k → Dot)
    (ha : ∀ i, (a i).1 < n) : (List.ofFn fun i => o (a i).1) ∈ queries o n := by
  refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk),
    List.mem_map.mpr ⟨List.ofFn a, mem_vectors.mpr ⟨List.length_ofFn, ?_⟩, ?_⟩⟩
  · intro b hb
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' a b).mp hb
    exact ha i
  · rw [List.map_ofFn]
    rfl

end VCSimpler.FO.TriangleGraph.Frame.Effective
