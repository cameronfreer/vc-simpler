module

public import VCSimpler.FO.Factorial
public import VCSimpler.FO.Tokens
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.EquivFin

/-! # Shared vertices and canonical block supports

The support map is shared across blocks. Each block has its own finite set
of places, including padding vertices unused by every point of the block.
-/

@[expose] public section

namespace VCSimpler.FO.Supports

variable {X V : Type*} [DecidableEq X] [DecidableEq V]

def N (n : ℕ) := Nat.factorial (n + 1)

/-- The trace of a selection of vertices on a set of points. -/
def trace (s : X → Finset V) (F : Finset X) (T : Finset V) :=
  F.filter fun x => s x ⊆ T

def closure (s : X → Finset V) (F S : Finset X) := trace s F (S.biUnion s)

def absent (s : X → Finset V) (F : Finset X) (v : V) :=
  F.filter fun x => v ∉ s x

def mult (s : X → Finset V) (F : Finset X) (W : Finset V) (A : Finset X) :=
  (W.filter fun v => absent s F v = A).card

/-- Two choices of the number of places absent throughout a closed subset. -/
inductive Rule where
  | factorial
  | power

namespace Rule

def total (r : Rule) (n k : ℕ) : ℕ :=
  match r with
  | .factorial => Nat.factorial (n + 1 - k)
  | .power => (2^n) ^ (n - k)

def width (r : Rule) (n : ℕ) : ℕ :=
  match r with
  | .factorial => n * Nat.factorial n
  | .power => (2^n)^n - (2^n)^(n-1)

def Counts (r : Rule) (P : Finset (Finset X)) (n : ℕ) (m : Finset X → ℕ) :=
  ∀ A ∈ P, m A + ∑ B ∈ P.filter (A ⊂ ·), m B = r.total n A.card

variable {F : Finset X} {P : Finset (Finset X)} {n : ℕ}

theorem canonical (r : Rule) (bound : F.card ≤ n) (whole : F ∈ P)
    (inside : ∀ A ∈ P, A ⊆ F) (inter : ∀ A ∈ P, ∀ B ∈ P, A ∩ B ∈ P) :
    ∃ m, r.Counts P n m ∧ ∀ A ∈ P, 0 < m A := by
  cases r
  · exact Factorial.canonical bound whole inside inter
  · exact Tokens.power bound inside

theorem unique (r : Rule) {m m' : Finset X → ℕ} (h : r.Counts P n m) (h' : r.Counts P n m')
    (A : Finset X) (ha : A ∈ P) : m A = m' A := by
  cases r
  · exact Factorial.unique h h' A ha
  · exact Tokens.unique (q := 2^n) (n := n) h h' A ha

end Rule

structure Block (n : ℕ) (s : X → Finset V) (F : Finset X)
    (P : Finset (Finset X)) (W : Finset V) (rule : Rule := .factorial) : Prop where
  bound : F.card ≤ n
  whole : F ∈ P
  empty : ∅ ∈ P
  single : ∀ x ∈ F, {x} ∈ P
  inside : ∀ A ∈ P, A ⊆ F
  inter : ∀ A ∈ P, ∀ B ∈ P, A ∩ B ∈ P
  places : ∀ x ∈ F, s x ⊆ W
  valid : ∀ v ∈ W, absent s F v ∈ P
  counts : rule.Counts P n (mult s F W)

variable {n : ℕ} {s : X → Finset V} {F S A : Finset X}
  {P : Finset (Finset X)} {W T : Finset V} {x : X}

omit [DecidableEq X] in
@[simp] theorem mem_trace : x ∈ trace s F T ↔ x ∈ F ∧ s x ⊆ T := Finset.mem_filter

omit [DecidableEq X] in
theorem subset_closure (h : S ⊆ F) : S ⊆ closure s F S := by
  intro x hx
  exact mem_trace.mpr ⟨h hx, fun v hv => Finset.mem_biUnion.mpr ⟨x,hx,hv⟩⟩

omit [DecidableEq X] in
theorem union_closure (h : S ⊆ F) : (closure s F S).biUnion s = S.biUnion s := by
  apply Finset.Subset.antisymm
  · exact Finset.biUnion_subset_iff_forall_subset.mpr fun _ hx => (mem_trace.mp hx).2
  intro v hv
  obtain ⟨x,hx,hv⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨x,subset_closure h hx,hv⟩

namespace Block

variable {rule : Rule}

theorem occurs (b : Block n s F P W rule) (ha : A ∈ P) :
    ∃ v ∈ W, absent s F v = A := by
  obtain ⟨m,hm,pos⟩ := rule.canonical b.bound b.whole b.inside b.inter
  have h := rule.unique b.counts hm A ha
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < mult s F W A by rw [h]; exact pos A ha)
  exact ⟨v,Finset.mem_filter.mp hv⟩

theorem trace_part (b : Block n s F P W rule) (T : Finset V) : trace s F T ∈ P := by
  have aux (D : Finset V) (hd : D ⊆ W) : trace s F (W \ D) ∈ P := by
    induction D using Finset.induction_on with
    | empty =>
      have eq : trace s F (W \ ∅) = F := by
        ext x
        simp only [mem_trace, Finset.sdiff_empty, and_iff_left_iff_imp]
        exact b.places x
      rw [eq]
      exact b.whole
    | @insert v D _ ih =>
      obtain ⟨hv,hd⟩ := Finset.insert_subset_iff.mp hd
      have eq : trace s F (W \ insert v D) = trace s F (W \ D) ∩ absent s F v := by
        ext x
        simp only [mem_trace, Finset.mem_inter, absent, Finset.mem_filter,
          Finset.subset_iff, Finset.mem_sdiff, Finset.mem_insert]
        grind
      rw [eq]
      exact b.inter _ (ih hd) _ (b.valid v hv)
  have eq : trace s F T = trace s F (W \ (W \ T)) := by
    ext x
    simp only [mem_trace]
    exact and_congr_right fun hx => by
      have sub := b.places x hx
      simp only [Finset.subset_iff, Finset.mem_sdiff] at sub ⊢
      grind
  rw [eq]
  exact aux _ Finset.sdiff_subset

theorem closure_le (b : Block n s F P W rule) (ha : A ∈ P) (hs : S ⊆ A) :
    closure s F S ⊆ A := by
  obtain ⟨v,_,rfl⟩ := b.occurs ha
  intro x hx
  obtain ⟨hf,sub⟩ := mem_trace.mp hx
  refine Finset.mem_filter.mpr ⟨hf,fun hv => ?_⟩
  obtain ⟨y,hy,hv⟩ := Finset.mem_biUnion.mp (sub hv)
  exact (Finset.mem_filter.mp (hs hy)).2 hv

theorem least (b : Block n s F P W rule) (hs : S ⊆ F) :
    IsLeast {A | A ∈ P ∧ S ⊆ A} (closure s F S) :=
  ⟨⟨b.trace_part _,subset_closure hs⟩,fun _ h => b.closure_le h.1 h.2⟩

/-- A covering block in which F is a part excludes any outside point
supported in the union. This is the only use of the covering hypothesis. -/
theorem level_closure {O : Finset X} (hf : F ⊆ O)
    (hs : S ⊆ F)
    (cover : ∀ x ∈ O, s x ⊆ F.biUnion s →
      ∃ G R U, Block n s G R U rule ∧ F ∈ R ∧ x ∈ G) :
    closure s O S = closure s F S := by
  ext x
  simp only [closure, mem_trace]
  refine ⟨fun ⟨hx,h⟩ => ⟨?_,h⟩,fun ⟨hx,h⟩ => ⟨hf hx,h⟩⟩
  have sub : s x ⊆ F.biUnion s := by
    intro v hv
    obtain ⟨y,hy,hv⟩ := Finset.mem_biUnion.mp (h hv)
    exact Finset.mem_biUnion.mpr ⟨y,hs hy,hv⟩
  obtain ⟨G,R,U,c,ha,hg⟩ := cover x hx sub
  exact c.closure_le ha hs (mem_trace.mpr ⟨hg,h⟩)

theorem level_least (b : Block n s F P W rule) {O : Finset X} (hf : F ⊆ O)
    (hs : S ⊆ F)
    (cover : ∀ x ∈ O, s x ⊆ F.biUnion s →
      ∃ G R U, Block n s G R U rule ∧ F ∈ R ∧ x ∈ G) :
    IsLeast {A | A ∈ P ∧ S ⊆ A} (closure s O S) := by
  rw [level_closure hf hs cover]
  exact b.least hs

private theorem missing_sum (ha : A ⊆ F) (valid : ∀ v ∈ W, absent s F v ∈ P) :
    (W \ A.biUnion s).card =
      mult s F W A + ∑ B ∈ P.filter (A ⊂ ·), mult s F W B := by
  have eq : W \ A.biUnion s = W.filter fun v =>
      absent s F v ∈ insert A (P.filter (A ⊂ ·)) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert]
    refine and_congr_right fun hv => ?_
    have valid := valid v hv
    have iff : v ∉ A.biUnion s ↔ A ⊆ absent s F v := by
      constructor
      · exact fun h x hx => Finset.mem_filter.mpr
          ⟨ha hx, fun hv => h (Finset.mem_biUnion.mpr ⟨x,hx,hv⟩)⟩
      · intro sub h
        obtain ⟨x,hx,hv⟩ := Finset.mem_biUnion.mp h
        exact (Finset.mem_filter.mp (sub hx)).2 hv
    rw [iff]
    exact ⟨fun h => (eq_or_ssubset_of_subset h).elim (fun e => .inl e.symm)
      (fun lt => .inr ⟨valid,lt⟩),fun h => h.elim (fun e => e.ge) (fun t => t.2.1)⟩
  rw [eq, ← Finset.sum_card_fiberwise_eq_card_filter, Finset.sum_insert (by simp)]
  rfl

/-- Count all vertices missing throughout a part, including padding. -/
theorem missing (b : Block n s F P W rule) (ha : A ∈ P) :
    (W \ A.biUnion s).card = rule.total n A.card := by
  rw [missing_sum (b.inside A ha) b.valid]
  exact b.counts A ha

/-- Restriction keeps the same places. Newly unused vertices become padding. -/
theorem restrict (b : Block n s F P W rule) (ha : A ∈ P) :
    Block n s A (P.filter (· ⊆ A)) W rule := by
  have sub := b.inside A ha
  have valid (v) (hv : v ∈ W) : absent s A v ∈ P.filter (· ⊆ A) := by
    have eq : absent s A v = A ∩ absent s F v := by
      ext x
      simp only [absent,Finset.mem_inter,Finset.mem_filter]
      exact ⟨fun h => ⟨h.1,sub h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [eq]
    exact Finset.mem_filter.mpr ⟨b.inter A ha _ (b.valid v hv),Finset.inter_subset_left⟩
  refine ⟨(Finset.card_le_card sub).trans b.bound,Finset.mem_filter.mpr ⟨ha,by rfl⟩,
    Finset.mem_filter.mpr ⟨b.empty,Finset.empty_subset _⟩,?_,
    fun _ h => (Finset.mem_filter.mp h).2,?_,fun x hx => b.places x (sub hx),valid,?_⟩
  · exact fun x hx => Finset.mem_filter.mpr ⟨b.single x (sub hx),Finset.singleton_subset_iff.mpr hx⟩
  · intro B hb C hc
    obtain ⟨hb,hba⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨b.inter B hb C (Finset.mem_filter.mp hc).1,
      Finset.Subset.trans Finset.inter_subset_left hba⟩
  · intro B hb
    obtain ⟨hb,hba⟩ := Finset.mem_filter.mp hb
    exact (missing_sum hba valid).symm.trans (b.missing hb)

theorem card_places (b : Block n s F P W rule) : W.card = rule.total n 0 := by
  simpa using b.missing b.empty

theorem card_union (b : Block n s F P W rule) (ha : A ∈ P) :
    (A.biUnion s).card = rule.total n 0 - rule.total n A.card := by
  have sub : A.biUnion s ⊆ W :=
    Finset.biUnion_subset_iff_forall_subset.mpr fun x hx => b.places x (b.inside A ha hx)
  rw [← b.missing ha, Finset.card_sdiff_of_subset sub, ← b.card_places]
  exact (Nat.sub_sub_self (Finset.card_le_card sub)).symm

theorem card_support (b : Block n s F P W rule) (hx : x ∈ F) :
    (s x).card = rule.width n := by
  have h := b.card_union (b.single x hx)
  cases rule
  · simpa [Rule.width, Rule.total, Nat.factorial_succ, Nat.succ_mul] using h
  · simpa [Rule.width, Rule.total] using h

theorem support_injective (b : Block n s F P W rule) {y : X} (hx : x ∈ F) (hy : y ∈ F)
    (h : s x ⊆ s y) : x = y := by
  have hit : x ∈ closure s F {y} := mem_trace.mpr ⟨hx,by simpa using h⟩
  exact Finset.mem_singleton.mp (b.closure_le (b.single y hy) (Finset.Subset.refl _) hit)

private theorem fiber_card (s : X → Finset V) (F : Finset X) (W : Finset V) (A : Finset X) :
    Fintype.card {v : W // absent s F v = A} = mult s F W A := by
  unfold mult
  rw [← Fintype.card_coe]
  exact Fintype.card_congr {
    toFun := fun v => ⟨v.val.val,Finset.mem_filter.mpr ⟨v.val.property,v.property⟩⟩
    invFun := fun v => ⟨⟨v.val,(Finset.mem_filter.mp v.property).1⟩,
      (Finset.mem_filter.mp v.property).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private theorem mult_zero (b : Block n s F P W rule) (ha : A ∉ P) : mult s F W A = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hw,rfl⟩ := Finset.mem_filter.mp hv
  exact ha (b.valid v hw)

/-- Matching exact absence fibers identifies all incidences simultaneously. -/
theorem unique {V' : Type*} [DecidableEq V'] {t : X → Finset V'} {U : Finset V'}
    (b : Block n s F P W rule) (c : Block n t F P U rule) :
    ∃ e : W ≃ U, ∀ x ∈ F, ∀ v : W, v.val ∈ s x ↔ (e v).val ∈ t x := by
  classical
  let f := fun v : W => absent s F v
  let g := fun v : U => absent t F v
  have h (A : Finset X) : Fintype.card {v // f v = A} = Fintype.card {v // g v = A} := by
    unfold f g
    rw [fiber_card, fiber_card]
    by_cases ha : A ∈ P
    · exact rule.unique b.counts c.counts A ha
    · rw [b.mult_zero ha,c.mult_zero ha]
  let e := fun A => Fintype.equivOfCardEq (h A)
  refine ⟨Equiv.ofFiberEquiv e,fun x hx v => ?_⟩
  have eq := congrArg (fun D : Finset X => x ∈ D) (Equiv.ofFiberEquiv_map e v)
  simp only [f,g,absent,Finset.mem_filter,hx,true_and] at eq
  exact not_iff_not.mp (iff_of_eq eq.symm)

/-- Realize a block with vertices indexed by an absence part and a copy number. -/
theorem realize (bound : F.card ≤ n) (whole : F ∈ P) (empty : ∅ ∈ P)
    (single : ∀ x ∈ F, {x} ∈ P) (inside : ∀ A ∈ P, A ⊆ F)
    (inter : ∀ A ∈ P, ∀ B ∈ P, A ∩ B ∈ P) (rule : Rule := .factorial) :
    ∃ (s : X → Finset (Finset X × ℕ)), ∃ W, Block n s F P W rule := by
  obtain ⟨m,hm,_⟩ := rule.canonical bound whole inside inter
  let copies := fun A : Finset X =>
    (Finset.range (m A)).image (Prod.mk A)
  let W := P.biUnion copies
  let s := fun x : X => W.filter fun v => x ∉ v.1
  have mem (A : Finset X) (i : ℕ) : (A,i) ∈ W ↔ A ∈ P ∧ i < m A := by
    simp [W,copies]
  have eq (v : Finset X × ℕ) (hv : v ∈ W) : absent s F v = v.1 := by
    have sub := inside v.1 ((mem v.1 v.2).mp hv).1
    ext x
    simp only [absent,Finset.mem_filter,s,hv,true_and,not_not,and_iff_right_iff_imp]
    exact fun h => sub h
  have cnt (A : Finset X) (ha : A ∈ P) : mult s F W A = m A := by
    have e : W.filter (fun v => absent s F v = A) = copies A := by
      ext ⟨B,i⟩
      rw [Finset.mem_filter, and_congr_right (fun h => by rw [eq _ h] :
        (B,i) ∈ W → (absent s F (B,i) = A ↔ B = A))]
      by_cases h : B = A
      · subst B
        simp [mem,copies,ha]
      · simp [h,Ne.symm h,copies]
    unfold mult
    rw [e, show (copies A).card = (Finset.range (m A)).card from
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
  refine ⟨s,W,bound,whole,empty,single,inside,inter,fun _ _ => Finset.filter_subset _ _,?_,?_⟩
  · intro v hv
    rw [eq v hv]
    exact ((mem v.1 v.2).mp hv).1
  · intro A ha
    rw [cnt A ha,Finset.sum_congr rfl (fun B hb => cnt B (Finset.mem_filter.mp hb).1)]
    exact hm A ha

end Block
end VCSimpler.FO.Supports
