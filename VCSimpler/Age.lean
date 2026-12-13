module

public import VCSimpler.TerminalTag
public import VCSimpler.Exactness
public import TauCeti.ModelTheory.Scott.Rank

/-! # At a fixed stage, the bound determines the age

A singleton is the only intermediate root needed. First put a top point
of grade j into any sufficiently high chart. Then protect that point
while attaching an arbitrary chart of grade j. Stabilization transports
this unrooted occurrence to every prescribed copy of its root.
-/

@[expose] public section

namespace VCSimpler.Reading

open Chart Context Coding TauCeti

variable {M N : Type*} [chartLanguage.Structure M] [chartLanguage.Structure N]
  {ξ : Ordinal.{0}} {l : M → Stamp} {k : N → Stamp}

theorem Occurs.bound {n} {D : Chart (Fin n) ξ} {xs} (o : Occurs l D xs) :
    ↑D.topGrade ≤ gradeBound ξ l :=
  (⟨_,D,xs,o⟩ : Context ξ l).grade_le_bound

theorem Receiver.has_point (r : Receiver ξ l) (d : ℕ+) (le : (d.val : ℕ∞) ≤ gradeBound ξ l) :
    ∃ xs, Occurs l (topPoint ξ d) xs := by
  have high : ∃ C : Context ξ l, d.val ≤ C.topGrade := by
    by_contra! h
    have bound : gradeBound ξ l ≤ ↑(d.val - 1) :=
      iSup_le fun C => ENat.natCast_le_natCast.mpr (Nat.le_sub_one_of_lt (h C))
    exact (Nat.sub_lt d.pos Nat.one_pos).not_ge (ENat.natCast_le_natCast.mp (le.trans bound))
  obtain ⟨C,hc⟩ := high
  let f := emptyMap C.size
  have nm : ¬ C.chart.Fixed f :=
    fun m => (d.pos.trans_le hc).ne' ((fixed_empty_iff _ _).mp m)
  obtain ⟨G,lc,rd,fix⟩ := fit_over_context (Generic.empty_embeds C.chart f)
    (Generic.empty_embeds (topPoint ξ d) (Fin.castAddEmb 1))
    ((topPoint_grade ξ d).trans_le hc) nm (fun i => Fin.elim0 i)
  obtain ⟨_,o,_⟩ := r.copy lc fix C.occurs
  exact ⟨_,o.pull r.1 rd⟩

theorem Receiver.age (r : Receiver ξ l) {n} (D : Chart (Fin n) ξ) :
    (∃ xs, Occurs l D xs) ↔ ↑D.topGrade ≤ gradeBound ξ l := by
  refine ⟨fun ⟨_,o⟩ => o.bound,fun le => ?_⟩
  let f := emptyMap n
  have e := Generic.empty_embeds D f
  by_cases h : D.topGrade = 0
  · obtain ⟨_,o,_⟩ := r.copy e ((fixed_empty_iff D f).mpr h)
      (xs := Fin.elim0) ⟨names_empty r.1,fun i => Fin.elim0 i⟩
    exact ⟨_,o⟩
  let d : ℕ+ := ⟨_,Nat.pos_of_ne_zero h⟩
  obtain ⟨_,p⟩ := r.has_point d le
  let g := Fin.castAddEmb (n := 0) 1
  obtain ⟨_,s⟩ := strip e (Generic.empty_embeds (topPoint ξ d) g) False
  have nm : ¬ (topPoint ξ d).Fixed g :=
    fun m => h ((topPoint_grade ξ d).symm.trans ((fixed_empty_iff _ _).mp m))
  have fixed := s.right_min (.inr ⟨(topPoint_grade ξ d).ge,nm,topPoint_flat ξ d⟩)
  obtain ⟨_,o,_⟩ := r.copy s.right fixed p
  exact ⟨_,o.pull r.1 s.left⟩

theorem Receiver.generic_of_stable (r : Receiver ξ l)
    (h : SelfStabilizesCompletely (L := chartLanguage) M ξ) :
    ExactAbove l ∅ (boundedClass ξ (gradeBound ξ l)) := by
  intro n A xs o _ m D fit labels
  refine ⟨fun ⟨_,occ⟩ => occ.bound,fun le => ?_⟩
  obtain ⟨v,occ⟩ := (r.age D).mpr le
  let a := v ∘ Fin.castAdd m
  have root : Occurs l A a := occ.pull r.1 (fit.embeds_of_labels labels)
  have same := (depth_iff r r root).mpr o
  obtain ⟨ys,bf⟩ := BFEquiv.exists_bfEquiv_append (β := ξ) m
    (h.bfEquiv_of_bfEquiv same) (v ∘ Fin.natAdd n)
  have eq : Fin.append a (v ∘ Fin.natAdd n) = v := by
    funext i
    induction i using Fin.addCases <;> simp [a]
  rw [eq] at bf
  exact ⟨ys,(depth_iff r r occ).mp bf⟩

universe u

/-- Inclusion of realized one-point back-and-forth types at a fixed depth.
The tuples themselves can have any finite length. -/
def LevelLE (ξ : Ordinal.{0}) (M N : Type*) [chartLanguage.Structure M] [chartLanguage.Structure N] :=
  ∀ (n : ℕ) (xs : Fin n → M), ∃ ys : Fin n → N, BFEquiv (L := chartLanguage) ξ n xs ys

/-- A chart transfer suffices for arbitrary tuples. Conversely, whole charts are tuples. -/
theorem levelLE_iff (r : Receiver ξ l) (s : Receiver ξ k) :
    LevelLE ξ M N ↔ gradeBound ξ l ≤ gradeBound ξ k := by
  constructor
  · intro h
    apply iSup_le
    intro C
    obtain ⟨_,bf⟩ := h _ C.point
    exact ((depth_iff r s C.occurs).mp bf).bound
  intro le n xs
  obtain ⟨C,hc⟩ := exists_cover r.1 xs
  choose f hf using fun i => hc (Set.mem_range_self i)
  obtain ⟨ys,occ⟩ := (s.age C.chart).mpr (C.grade_le_bound.trans le)
  exact ⟨ys ∘ f, (show C.point ∘ f = xs from funext hf) ▸
    ((depth_iff r s C.occurs).mpr occ).comp f⟩

theorem LevelLE.of_potential {X Y : Type u} [chartLanguage.Structure X] [chartLanguage.Structure Y]
    (h : PotentialIso (L := chartLanguage) X Y) (ξ : Ordinal.{0}) : LevelLE ξ X Y := by
  intro n xs
  have agree := potentialIso_iff_bfEquiv_all.mp h (Ordinal.lift.{u} (ξ + n))
  obtain ⟨ys,bf⟩ := BFEquiv.exists_bfEquiv_append (β := ξ) n
    ((BFEquiv.lift _ _ _).mp agree) xs
  exact ⟨ys,by simpa [Function.comp_def] using bf.comp (Fin.natAdd 0)⟩

end VCSimpler.Reading
