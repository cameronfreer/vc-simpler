module

public import VCSimpler.FO.AuxiliaryProjection
public import VCSimpler.FO.AuxiliaryObstruction
import Mathlib.Data.Set.Finite.Lattice

/-! # The finite similarity of a nonnear node

At Lean level i, the projection from level m uses threshold tₘ₊₁.
Once y misses such a projection, its similarity to any center of that
projection persists at all later projections. This gives the value r(y)
from the exceptional models argument, without any cofinality assumption.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language

variable {M : Type*} [lang.Structure M]

/-- The center z witnesses a finite value d at a missed projection.
The witnessing level m need not be the first miss. -/
structure CutWitness (ord : OrderLaws M) (i : ℕ) (y : M) (m : ℕ) (z d : M) : Prop where
  projected : Projected i m z
  similarity : Similarity i y z d
  below : Below d (ord.value (m+1))

def HasCutValue (ord : OrderLaws M) (i : ℕ) (y d : M) : Prop :=
  ∃ m z, CutWitness ord i y m z d

variable {ord : OrderLaws M} {i j m : ℕ} {y z w d e : M}

private theorem threshold_le_iff (ord : OrderLaws M) (hd : InOrder d) (k : ℕ) :
    (ord.value k = d ∨ Below (ord.value k) d) ↔ ¬ Below d (ord.value k) := by
  constructor
  · intro high low
    exact ord.irrefl d (high.elim (fun eq => eq ▸ low) (ord.trans _ _ _ low))
  · intro high
    rcases ord.linear _ _ (ord.value_mem k) hd with eq | lt | gt
    · exact .inl eq
    · exact .inr lt
    · exact (high gt).elim

/-- For a known off-diagonal similarity, the full-ball lemma is a
comparison in the order sort. Equality to the threshold counts as inside. -/
theorem Projected.iff_of_similarity (center : Projected i m z) (ord : OrderLaws M)
    (nodes : NodeLaws M) (marks : MarkLaws M) (supply : ChildSupply M)
    (sim : Similarity i y z d) :
    Projected i m y ↔ ¬ Below d (ord.value (m+1)) := by
  refine ⟨fun a => a.similarity_ge center ord nodes marks sim, fun high => ?_⟩
  obtain ⟨ny, _, _, hd⟩ := nodes.similarity_typed _ _ _ _ sim
  exact center.of_mem_ball ord nodes marks supply
    ⟨ny, .inr ⟨d, nodes.symm _ _ _ _ sim, (threshold_le_iff ord hd _).mpr high⟩⟩

/-- Any representative of a missed projection gives a witness. -/
theorem Projected.exists_cutWitness (center : Projected i m z) (ord : OrderLaws M)
    (nodes : NodeLaws M) (marks : MarkLaws M) (supply : ChildSupply M)
    (hy : Node i y) (miss : ¬ Projected i m y) : ∃ d, CutWitness ord i y m z d := by
  have ne : y ≠ z := fun eq => miss (eq.symm ▸ center)
  obtain ⟨d, sim⟩ := (nodes.similarity i y z hy center.node ne).exists
  refine ⟨d, center, sim, ?_⟩
  by_contra high
  exact miss ((center.iff_of_similarity ord nodes marks supply sim).mpr high)

namespace CutWitness

theorem value (h : CutWitness ord i y m z d) : HasCutValue ord i y d :=
  ⟨m, z, h⟩

theorem not_projected (h : CutWitness ord i y m z d) (nodes : NodeLaws M)
    (marks : MarkLaws M) : ¬ Projected i m y :=
  fun a => a.similarity_ge h.projected ord nodes marks h.similarity h.below

/-- Later centers lie in the same projected ball as z. If distinct from z,
they are strictly closer to z than y is. -/
theorem later (h : CutWitness ord i y m z d) (nodes : NodeLaws M) (marks : MarkLaws M)
    (le : m ≤ j) (center : Projected i j w) : Similarity i y w d := by
  have hw := center.mono marks h.projected.le le
  rcases (hw.mem_ball h.projected ord nodes marks).2 with rfl | ⟨s, zw, high⟩
  · exact h.similarity
  · apply nodes.similarity_of_closer ord h.similarity zw
    exact high.elim (fun eq => eq ▸ h.below) (ord.trans _ _ _ h.below)

end CutWitness

namespace HasCutValue

theorem node (h : HasCutValue ord i y d) (nodes : NodeLaws M) : Node i y := by
  obtain ⟨_, _, a⟩ := h
  exact (nodes.similarity_typed _ _ _ _ a.similarity).1

theorem inOrder (h : HasCutValue ord i y d) : InOrder d := by
  obtain ⟨_, _, a⟩ := h
  exact (ord.typed _ _ a.below).1

theorem floor (h : HasCutValue ord i y d) (nodes : NodeLaws M) : ¬ Below d (ord.value 0) := by
  obtain ⟨_, _, a⟩ := h
  exact nodes.floor _ _ _ _ _ a.similarity (ord.threshold_value 0)

theorem not_near (h : HasCutValue ord i y d) (nodes : NodeLaws M)
    (marks : MarkLaws M) : ¬ Near i y := by
  obtain ⟨m, _, a⟩ := h
  exact fun near => a.not_projected nodes marks (near m a.projected.le)

/-- Even in an earlier projection one can find a representative giving d.
Choose it at a level common to the requested projection and the witness. -/
theorem representative (h : HasCutValue ord i y d) (nodes : NodeLaws M)
    (marks : MarkLaws M) (le : i ≤ j) : ∃ w, Projected i j w ∧ Similarity i y w d := by
  obtain ⟨m, _, a⟩ := h
  obtain ⟨w, hw⟩ := projected_nonempty nodes marks (le.trans (le_max_right m j))
  exact ⟨w, hw.mono marks le (le_max_right m j), a.later nodes marks (le_max_left m j) hw⟩

/-- Independence of both the witnessing level and the projected center. -/
theorem unique (h : HasCutValue ord i y d) (g : HasCutValue ord i y e)
    (nodes : NodeLaws M) (marks : MarkLaws M) : d = e := by
  obtain ⟨_, _, a⟩ := g
  obtain ⟨w, hw, sim⟩ := h.representative nodes marks a.projected.le
  obtain ⟨ny, nw, ne, _⟩ := nodes.similarity_typed _ _ _ _ sim
  exact (nodes.similarity i y w ny nw ne).unique sim (a.later nodes marks le_rfl hw)

/-- Once the threshold exceeds d, every representative gives d. -/
theorem similarity (h : HasCutValue ord i y d) (nodes : NodeLaws M)
    (marks : MarkLaws M) (center : Projected i j w) (lt : Below d (ord.value (j+1))) :
    Similarity i y w d := by
  obtain ⟨z, hz, sim⟩ := h.representative nodes marks center.le
  have a : CutWitness ord i y j z d := ⟨hz, sim, lt⟩
  exact a.later nodes marks le_rfl center

/-- The same value tests membership at every level from i onwards. -/
theorem projected_iff (h : HasCutValue ord i y d) (nodes : NodeLaws M)
    (marks : MarkLaws M) (supply : ChildSupply M) (le : i ≤ j) :
    Projected i j y ↔ ¬ Below d (ord.value (j+1)) := by
  obtain ⟨_, center, sim⟩ := h.representative nodes marks le
  exact center.iff_of_similarity ord nodes marks supply sim

/-- Include all indices in the test. There is no projection from a
lower level, and the comparison at an eligible level is weak. -/
theorem projected_iff_le (h : HasCutValue ord i y d) (nodes : NodeLaws M)
    (marks : MarkLaws M) (supply : ChildSupply M) (j : ℕ) :
    Projected i j y ↔ i ≤ j ∧ (ord.value (j+1) = d ∨ Below (ord.value (j+1)) d) := by
  rw [threshold_le_iff ord h.inOrder]
  exact ⟨fun a => ⟨a.le, (h.projected_iff nodes marks supply a.le).mp a⟩,
    fun ⟨le, high⟩ => (h.projected_iff nodes marks supply le).mpr high⟩

/-- At the node's own level this tests the original mark. -/
theorem marked_iff (h : HasCutValue ord i y d) (nodes : NodeLaws M)
    (marks : MarkLaws M) (supply : ChildSupply M) :
    Marked i y ↔ ¬ Below d (ord.value (i+1)) := by
  rw [← h.projected_iff nodes marks supply le_rfl]
  constructor
  · exact fun hy => ⟨y, hy, .refl (h.node nodes)⟩
  · rintro ⟨_, hz, a⟩
    exact a.marked marks hz

/-- The value is witnessed by every center at every missed level. -/
theorem witness (h : HasCutValue ord i y d) (nodes : NodeLaws M)
    (marks : MarkLaws M) (supply : ChildSupply M) (center : Projected i m z)
    (miss : ¬ Projected i m y) : CutWitness ord i y m z d := by
  have lt := not_not.mp (mt (h.projected_iff nodes marks supply center.le).mpr miss)
  exact ⟨center, h.similarity nodes marks center lt, lt⟩

end HasCutValue

/-- Values below the threshold are exactly recoverable from a similarity
to any given projected center, including a copy of a path node. -/
theorem Projected.hasCutValue_iff (center : Projected i m z) (nodes : NodeLaws M)
    (marks : MarkLaws M) (lt : Below d (ord.value (m+1))) :
    HasCutValue ord i y d ↔ Similarity i y z d :=
  ⟨fun h => h.similarity nodes marks center lt, fun sim => ⟨m, z, center, sim, lt⟩⟩

theorem exists_missed_projection (bad : ¬ Near i y) : ∃ m, i ≤ m ∧ ¬ Projected i m y := by
  simpa [Near] using bad

open scoped Classical in
/-- The least index of a missed projection, possibly i itself. -/
noncomputable def firstMiss (bad : ¬ Near i y) : ℕ := Nat.find (exists_missed_projection bad)

theorem firstMiss_spec (bad : ¬ Near i y) :
    i ≤ firstMiss bad ∧ ¬ Projected i (firstMiss bad) y := by
  classical
  exact Nat.find_spec (exists_missed_projection bad)

theorem projected_iff_lt_firstMiss (marks : MarkLaws M) (bad : ¬ Near i y) (le : i ≤ j) :
    Projected i j y ↔ j < firstMiss bad := by
  classical
  obtain ⟨start, miss⟩ := firstMiss_spec bad
  constructor
  · exact fun a => lt_of_not_ge fun ge => miss (a.mono marks start ge)
  · exact fun lt => not_not.mp fun fail => Nat.find_min (exists_missed_projection bad) lt ⟨le, fail⟩

section

variable (ord : OrderLaws M) (nodes : NodeLaws M) (marks : MarkLaws M)
  (supply : ChildSupply M) (hy : Node i y) (bad : ¬ Near i y)

include nodes marks supply hy bad in
theorem exists_first_cutWitness :
    ∃ z d, CutWitness ord i y (firstMiss bad) z d := by
  obtain ⟨le, miss⟩ := firstMiss_spec bad
  obtain ⟨z, center⟩ := projected_nonempty nodes marks le
  exact ⟨z, center.exists_cutWitness ord nodes marks supply hy miss⟩

include nodes marks supply hy bad in
theorem existsUnique_cutValue : ∃! d, HasCutValue ord i y d := by
  obtain ⟨_, d, h⟩ := exists_first_cutWitness ord nodes marks supply hy bad
  exact ⟨d, h.value, fun _ g => g.unique h.value nodes marks⟩

include nodes marks supply hy in
theorem not_near_iff_cutValue : ¬ Near i y ↔ ∃ d, HasCutValue ord i y d :=
  ⟨fun miss => (existsUnique_cutValue ord nodes marks supply hy miss).exists,
    fun ⟨_, h⟩ => h.not_near nodes marks⟩

/-- The manuscript's finite r(y), defined only for a nonnear node. -/
noncomputable def cutValue (hy : Node i y) (bad : ¬ Near i y) : M :=
  (existsUnique_cutValue ord nodes marks supply hy bad).choose

theorem cutValue_spec : HasCutValue ord i y (cutValue ord nodes marks supply hy bad) :=
  (existsUnique_cutValue ord nodes marks supply hy bad).choose_spec.1

theorem cutValue_first (center : Projected i (firstMiss bad) z) :
    CutWitness ord i y (firstMiss bad) z (cutValue ord nodes marks supply hy bad) :=
  (cutValue_spec ord nodes marks supply hy bad).witness nodes marks supply center
    (firstMiss_spec bad).2

theorem cutValue_later (le : firstMiss bad ≤ j) (center : Projected i j z) :
    Similarity i y z (cutValue ord nodes marks supply hy bad) := by
  have a := center.mono marks (firstMiss_spec bad).1 le
  exact (cutValue_first ord nodes marks supply hy bad a).similarity

theorem projected_iff_cutValue (j : ℕ) :
    let d := cutValue ord nodes marks supply hy bad
    Projected i j y ↔ i ≤ j ∧ (ord.value (j+1) = d ∨ Below (ord.value (j+1)) d) :=
  (cutValue_spec ord nodes marks supply hy bad).projected_iff_le nodes marks supply j

end

/-- Read r(y) directly in a model of the order, node, mark and unmarked
child clauses. The first center witnesses it, all subsequent centers
recover it, and the single order comparison decides every projection. -/
theorem model_cutValue (ho : M ⊨ orderTheory) (hn : M ⊨ nodeTheory)
    (hm : M ⊨ markTheory) (hc : M ⊨ childSupplyTheory) (hy : Node i y) (bad : ¬ Near i y) :
    let ord := (model_order_iff M).mp ho
    ∃! d : M, (∃ z, CutWitness ord i y (firstMiss bad) z d) ∧
      (∀ j ≥ firstMiss bad, ∀ z, Projected i j z → Similarity i y z d) ∧
      ∀ j, Projected i j y ↔ i ≤ j ∧ (ord.value (j+1) = d ∨ Below (ord.value (j+1)) d) := by
  let ord := (model_order_iff M).mp ho
  have nodes := (model_node_iff M).mp hn
  have marks := (model_mark_iff M).mp hm
  have supply := (model_childSupply_iff M).mp hc
  obtain ⟨z, d, a⟩ := exists_first_cutWitness ord nodes marks supply hy bad
  refine ⟨d, ⟨⟨z, a⟩, fun _ le _ center => a.later nodes marks le center,
    a.value.projected_iff_le nodes marks supply⟩, ?_⟩
  rintro e ⟨⟨_, b⟩, _⟩
  exact b.value.unique a.value nodes marks

/-- Choose one level above the prescribed height and all finite r-values
of a finite diagram. The bound works simultaneously at all later levels.
Entries of the diagram need not all be nodes or lie on the same level. -/
theorem exists_level_above_cutValues (ord : OrderLaws M) (nodes : NodeLaws M)
    (marks : MarkLaws M) {F : Set M} (fin : F.Finite) (height : ℕ) :
    ∃ m > height, ∀ j ≥ m, ∀ y ∈ F, ∀ i d, HasCutValue ord i y d →
      i ≤ j ∧ Below d (ord.value (j+1)) := by
  have bound (y : M) : ∃ r, ∀ i d, HasCutValue ord i y d →
      i ≤ r ∧ Below d (ord.value (r+1)) := by
    by_cases finite : ∃ i d, HasCutValue ord i y d
    · obtain ⟨i, d, r, z, a⟩ := finite
      refine ⟨r, fun k e b => ?_⟩
      have eq : i = k := by
        by_contra ne
        exact ord.disjoint (.nodes i) (.nodes k) (by simpa using ne) y
          (a.value.node nodes) (b.node nodes)
      subst k
      have de := a.value.unique b nodes marks
      exact ⟨a.projected.le, de ▸ a.below⟩
    · exact ⟨0, fun i d a => (finite ⟨i, d, a⟩).elim⟩
  choose r hr using bound
  obtain ⟨b, hb⟩ := (fin.image r).bddAbove
  refine ⟨max height b + 1, Nat.lt_succ_of_le (le_max_left _ _), ?_⟩
  intro j hj y hy i d a
  obtain ⟨le, lt⟩ := hr y i d a
  have rb : r y ≤ b := hb (Set.mem_image_of_mem r hy)
  have rj : r y < j := lt_of_lt_of_le (Nat.lt_succ_of_le (rb.trans (le_max_right _ _))) hj
  exact ⟨le.trans rj.le, ord.trans _ _ _ lt (ord.value_lt (Nat.succ_lt_succ rj))⟩

/-- A single finite marked path witnesses all finite values on the diagram.
In particular a similarity below the final threshold recovers the value. -/
theorem exists_markedThrough_cutValues (ord : OrderLaws M) (nodes : NodeLaws M)
    (marks : MarkLaws M) {F : Set M} (fin : F.Finite) (height : ℕ) :
    ∃ m > height, ∃ p : ℕ → M, MarkedThrough m p ∧
      ∀ y ∈ F, ∀ i d, HasCutValue ord i y d ↔
        i ≤ m ∧ Similarity i y (p i) d ∧ Below d (ord.value (m+1)) := by
  obtain ⟨m, big, high⟩ := exists_level_above_cutValues ord nodes marks fin height
  obtain ⟨p, path⟩ := exists_markedThrough nodes marks m
  have center (i) (le : i ≤ m) : Projected i m (p i) :=
    ⟨p m, path.marked m le_rfl, path.ancestor marks le le_rfl⟩
  refine ⟨m, big, p, path, fun y hy i d => ?_⟩
  constructor
  · intro a
    obtain ⟨le, lt⟩ := high m le_rfl y hy i d a
    exact ⟨le, a.similarity nodes marks (center i le) lt, lt⟩
  · rintro ⟨le, sim, lt⟩
    exact ((center i le).hasCutValue_iff nodes marks lt).mpr sim

end VCSimpler.FO.Auxiliary
