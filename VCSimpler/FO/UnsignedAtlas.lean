module

public import VCSimpler.FO.UnsignedSystems

/-! # Gluing coherent enumerated blocks into an unsigned system

An atlas need only cover finite subsets. Its charts need not be closed
under restriction or renumbering. The induced system supplies both.
-/

@[expose] public section

namespace VCSimpler.FO

open Finset

namespace UnsignedCode

variable {m n : ℕ} {q : Data (Fin m)} {p : Data (Fin n)}

namespace Embedding

variable (e : Embedding q p)

theorem map_cuts (B : Finset (Fin m)) (t : ℕ) :
    (q.cuts B t).map e.toEmbedding = p.cuts (B.map e.toEmbedding) t := by
  simp only [Data.cuts,filter_map,Function.comp_def,e.row]

theorem reflect_change {B W : Finset (Fin m)}
    (h : Unsigned.Change p.part p.grade (B.map e.toEmbedding) (W.map e.toEmbedding)) :
    Unsigned.Change q.part q.grade B W := by
  refine ⟨map_subset_map.mp h.1,?_⟩
  intro A E a b sub grade fixed
  apply map_injective e.toEmbedding
  rw [map_inter,map_inter]
  apply h.2 ((e.part _).mp a) ((e.part _).mp b) (map_subset_map.mpr sub)
  · rw [← map_inter,← map_inter,e.grade,e.grade,grade]
  · rw [← map_inter,← map_inter,fixed]

theorem map_change (onto : Function.Surjective e) {B W : Finset (Fin m)}
    (h : Unsigned.Change q.part q.grade B W) :
    Unsigned.Change p.part p.grade (B.map e.toEmbedding) (W.map e.toEmbedding) := by
  refine ⟨map_subset_map.mpr h.1,?_⟩
  intro A E a b sub grade fixed
  have full : univ.map e.toEmbedding = univ := map_univ_of_surjective onto
  obtain ⟨U,_,rfl⟩ := subset_map_iff.mp (show A ⊆ univ.map e.toEmbedding by
    rw [full]; exact subset_univ A)
  obtain ⟨V,_,rfl⟩ := subset_map_iff.mp (show E ⊆ univ.map e.toEmbedding by
    rw [full]; exact subset_univ E)
  rw [← map_inter,← map_inter,e.grade,e.grade] at grade
  rw [← map_inter,← map_inter] at fixed ⊢
  exact congrArg (Finset.map e.toEmbedding) (h.2 ((e.part _).mpr a) ((e.part _).mpr b)
    (map_subset_map.mp sub) grade (map_injective _ fixed))

theorem reflect_legal {B : Finset (Fin m)} {r : ℕ → Finset (Fin m)}
    (h : Unsigned.Legal p.part p.grade p.cuts (B.map e.toEmbedding)
      (fun t => (r t).map e.toEmbedding)) :
    Unsigned.Legal q.part q.grade q.cuts B r := by
  constructor
  · exact fun t ht => map_injective _ (h.positive t ht)
  · exact fun t => map_subset_map.mp (h.nested t)
  · rcases h.cap with low|high
    · left
      intro t ht
      apply map_injective e.toEmbedding
      rw [e.map_cuts]
      exact low t (by rwa [e.grade])
    · right
      exact fun t ht => map_injective _ (high t (by rwa [e.grade]))
  · apply e.reflect_change
    have a := h.start
    rwa [e.grade] at a
  · exact fun t ht => e.reflect_change (h.step t (by rwa [e.grade]))

/-- All block laws pull back through a bijective block embedding. -/
theorem reflect_laws (onto : Function.Surjective e) (L : Laws p) : Laws q := by
  constructor
  · exact (e.part _).mpr (by rw [map_empty]; exact L.empty)
  · exact (e.part _).mpr e.image_part
  · intro i
    exact (e.part _).mpr (by rw [map_singleton]; exact L.single _)
  · intro A E a b
    exact (e.part _).mpr (by
      rw [map_inter]
      exact L.inter ((e.part _).mp a) ((e.part _).mp b))
  · intro B A a
    rw [← e.grade (B ∩ A),← e.grade B,map_inter]
    exact L.mono _ _ ((e.part _).mp a)
  · intro B A a
    apply e.reflect_legal
    simp only [map_inter,e.map_cuts]
    exact L.legal _ _ ((e.part _).mp a)
  · intro B A a g i hi
    rw [← e.row B i,← e.row (B ∩ A) i,map_inter]
    apply L.agree _ _ ((e.part _).mp a)
    · rw [← map_inter,e.grade,e.grade,g]
    · rw [← map_inter]
      exact (mem_map' _).mpr hi
  · intro B A a R h
    have d := e.map_change onto h
    rw [map_inter] at d
    obtain ⟨W,w,fix,grade⟩ := L.lifts _ _ ((e.part _).mp a) d
    obtain ⟨U,_,rfl⟩ := subset_map_iff.mp w.1
    rw [← map_inter] at fix
    rw [e.grade,e.grade] at grade
    exact ⟨U,e.reflect_change w,map_injective _ fix,grade⟩

/-- Inverse block embedding, with its action on points. -/
theorem inverse (onto : Function.Surjective e) (L : Laws q) :
    ∃ f : Embedding p q, ∀ x, f (e x) = x := by
  let u := Equiv.ofBijective e.toEmbedding ⟨e.toEmbedding.injective,onto⟩
  let f := u.symm.toEmbedding
  have back (B : Finset (Fin n)) : (B.map f).map e.toEmbedding = B := by
    rw [map_map]
    have id : f.trans e.toEmbedding = Function.Embedding.refl _ :=
      Function.Embedding.ext fun x => u.apply_symm_apply x
    rw [id,map_refl]
  refine ⟨⟨f,?_,?_,?_,?_⟩,fun x => u.symm_apply_apply x⟩
  · rw [show univ.map f = univ from map_univ_equiv u.symm]
    exact L.whole
  · intro B
    rw [e.part (B.map f),back]
  · intro B
    rw [← e.grade (B.map f),back]
  · intro B x
    rw [← e.row (B.map f) (f x),back,show e (f x) = x from u.apply_symm_apply x]

end Embedding

/-- Admissibility passes to all closed embeddings, including a reindexing
of the entire block. -/
theorem Admissible.of_embedding (h : Admissible p) (e : Embedding q p) : Admissible q := by
  rcases lt_or_eq_of_le e.le with lt|eq
  · exact h.subblock e lt
  subst m
  have onto : Function.Surjective e :=
    (Finite.injective_iff_surjective.mp e.toEmbedding.injective)
  have L := e.reflect_laws onto h.laws
  obtain ⟨g,left⟩ := e.inverse onto L
  refine admissible_iff.mpr ⟨L,fun _ lt _ f => h.subblock (f.trans e) lt,?_⟩
  intro E part lt a _ A i sub d small D hd j same
  have le : (i.trans e).range ⊆ E.map e.toEmbedding := by
    change univ.map (i.toEmbedding.trans e.toEmbedding) ⊆ _
    rw [← map_map]
    exact map_subset_map.mpr sub
  obtain ⟨f,hf⟩ := h.copy ((e.part E).mp part) (by rwa [card_map]) (i.trans e) le
    (by rwa [card_map]) hd j same
  refine ⟨f.trans g,fun x => ?_⟩
  change g (f (j x)) = i x
  rw [hf]
  exact left _

theorem Admissible.pullback_closed (h : Admissible p) (f : Fin m ↪ Fin n)
    (closed : p.part (univ.map f)) : Admissible (p.pullback f) :=
  h.of_embedding (Embedding.pullback p f closed)

theorem Admissible.reindex (h : Admissible p) (f : Fin m ≃ Fin n) :
    Admissible (p.pullback f.toEmbedding) :=
  h.pullback_closed _ (by rw [map_univ_equiv]; exact h.laws.whole)

end UnsignedCode

namespace Unsigned

open UnsignedCode

/-- A family of enumerated blocks covering X. Agreement is required only
on identical finite subsets, and only at points of the mask for rows. -/
structure Atlas (X : Type) where
  chart : ∀ {n : ℕ}, (Fin n ↪ X) → Data (Fin n) → Prop
  admitted : ∀ {n} {e : Fin n ↪ X} {p}, chart e p → Admissible p
  cover : ∀ B : Finset X, ∃ n, ∃ (e : Fin n ↪ X) (p : Data (Fin n)),
    chart e p ∧ B ⊆ univ.map e
  agree : ∀ {m n} {e : Fin m ↪ X} {f : Fin n ↪ X} {p q}, chart e p → chart f q →
    ∀ B C, B.map e = C.map f →
      (p.part B ↔ q.part C) ∧ p.grade B = q.grade C ∧
      ∀ x ∈ B, ∀ y ∈ C, e x = f y → p.row B x = q.row C y

namespace Atlas

variable {X : Type} {m n : ℕ} {e : Fin n ↪ X} {p : Data (Fin n)} (a : Atlas X)

/-- The chart and local mask selected for one finite subset. -/
structure Piece (B : Finset X) where
  n : ℕ
  emb : Fin n ↪ X
  table : Data (Fin n)
  valid : a.chart emb table
  mask : Finset (Fin n)
  image : mask.map emb = B

theorem piece_exists (B : Finset X) : Nonempty (a.Piece B) := by
  obtain ⟨k,f,q,h,sub⟩ := a.cover B
  obtain ⟨C,_,eq⟩ := subset_map_iff.mp sub
  exact ⟨⟨k,f,q,h,C,eq.symm⟩⟩

noncomputable def piece (B : Finset X) : a.Piece B := Classical.choice (a.piece_exists B)

variable {a} {B : Finset X}

theorem Piece.preimage (r : a.Piece B) {x : X} (hx : x ∈ B) :
    ∃ i ∈ r.mask, r.emb i = x := by
  rw [← r.image] at hx
  exact mem_map.mp hx

variable [DecidableEq X]

/-- A chart gives a row entry on the mask and zero everywhere else. -/
noncomputable def Piece.entry (r : a.Piece B) (x : X) : ℕ :=
  if hx : x ∈ B then r.table.row r.mask (r.preimage hx).choose else 0

theorem Piece.entry_eq (r : a.Piece B) {x : X} (hx : x ∈ B) :
    ∃ i ∈ r.mask, r.emb i = x ∧ r.entry x = r.table.row r.mask i := by
  have h := (r.preimage hx).choose_spec
  exact ⟨_,h.1,h.2,by simp [entry,hx]⟩

variable (a)

/-- Each finite set may use a different chart. -/
noncomputable def data : Data X where
  part B := (a.piece B).table.part (a.piece B).mask
  grade B := (a.piece B).table.grade (a.piece B).mask
  row B := (a.piece B).entry
  empty := by
    have h := (a.piece ∅).image
    rw [map_eq_empty] at h
    rw [h]
    exact (a.piece ∅).table.empty
  bound B := by
    have h := congrArg Finset.card (a.piece B).image
    rw [card_map] at h
    exact ((a.piece B).table.bound _).trans h.le
  positive {B x} hx := by
    obtain ⟨i,hi,_,eq⟩ := (a.piece B).entry_eq hx
    rw [eq]
    exact (a.piece B).table.positive hi
  le {B x} hx := by
    obtain ⟨i,hi,_,eq⟩ := (a.piece B).entry_eq hx
    rw [eq]
    exact (a.piece B).table.le hi
  outside {B x} hx := by simp [Piece.entry,hx]

theorem part_map (h : a.chart e p) (C : Finset (Fin n)) :
    p.part C ↔ a.data.part (C.map e) :=
  (a.agree h (a.piece _).valid C _ (a.piece (C.map e)).image.symm).1

theorem grade_map (h : a.chart e p) (C : Finset (Fin n)) :
    a.data.grade (C.map e) = p.grade C :=
  (a.agree (a.piece _).valid h _ C (a.piece (C.map e)).image).2.1

theorem row_map (h : a.chart e p) (C : Finset (Fin n)) (i : Fin n) :
    a.data.row (C.map e) (e i) = p.row C i := by
  by_cases hi : i ∈ C
  · let r := a.piece (C.map e)
    obtain ⟨j,hj,eq,val⟩ := r.entry_eq ((mem_map' e).mpr hi)
    exact val.trans ((a.agree r.valid h _ _ r.image).2.2 j hj i hi eq)
  · rw [a.data.outside ((mem_map' e).not.mpr hi),p.outside hi]

theorem closed (h : a.chart e p) : a.data.part (univ.map e) :=
  (a.part_map h _).mp (a.admitted h).laws.whole

theorem inter : InterClosed a.data.part := by
  intro A B ha hb
  obtain ⟨k,f,q,h,sub⟩ := a.cover (A ∪ B)
  obtain ⟨U,_,rfl⟩ := subset_map_iff.mp (subset_union_left.trans sub)
  obtain ⟨V,_,rfl⟩ := subset_map_iff.mp (subset_union_right.trans sub)
  rw [← map_inter]
  exact (a.part_map h _).mp ((a.admitted h).laws.inter
    ((a.part_map h _).mpr ha) ((a.part_map h _).mpr hb))

omit [DecidableEq X] in
/-- Factor any enumeration into a chart containing its image. -/
theorem factor {f : Fin m ↪ X} (sub : univ.map f ⊆ univ.map e) :
    ∃ g : Fin m ↪ Fin n, g.trans e = f := by
  choose t ht using fun i => mem_map.mp (sub (mem_map_of_mem f (mem_univ i)))
  have tinj : Function.Injective t := by
    intro i j eq
    exact f.injective ((ht i).2.symm.trans ((congrArg e eq).trans (ht j).2))
  exact ⟨⟨t,tinj⟩, Function.Embedding.ext fun i => (ht i).2⟩

/-- A closed enumeration embeds as a subblock in any containing chart. -/
def embedding {f : Fin m ↪ X} (h : a.chart e p) (g : Fin m ↪ Fin n)
    (eq : g.trans e = f) (hf : a.data.part (univ.map f)) :
    UnsignedCode.Embedding (enumerate a.data f) p where
  toEmbedding := g
  image_part := (a.part_map h _).mpr (by rw [map_map,eq]; exact hf)
  part C := by
    rw [a.part_map h,map_map,eq]
    rfl
  grade C := by
    rw [← a.grade_map h,map_map,eq]
    rfl
  row C x := by
    rw [← a.row_map h,map_map,eq]
    subst f
    rfl

noncomputable def system : System X where
  data := a.data
  inter := a.inter
  cover B := by
    obtain ⟨n,e,p,h,sub⟩ := a.cover B
    exact ⟨_,a.closed h,sub⟩
  admitted f hf := by
    obtain ⟨n,e,p,h,sub⟩ := a.cover (univ.map f)
    obtain ⟨g,eq⟩ := factor sub
    exact (a.admitted h).of_embedding (a.embedding h g eq hf)

theorem enumerate_eq (h : a.chart e p) : enumerate a.system.data e = p := by
  have hp : (enumerate a.system.data e).part = p.part :=
    funext fun B => propext (a.part_map h B).symm
  have hg : (enumerate a.system.data e).grade = p.grade := funext (a.grade_map h)
  have hr : (enumerate a.system.data e).row = p.row :=
    funext fun B => funext (a.row_map h B)
  generalize enumerate a.system.data e = q at hp hg hr ⊢
  cases p
  cases q
  dsimp only at hp hg hr
  cases hp
  cases hg
  cases hr
  rfl


/-- The closed enumerations in the completed family are precisely the
enumerated subblocks of the original charts. -/
theorem subblock_iff (f : Fin m ↪ X) (q : Data (Fin m)) :
    a.system.data.part (univ.map f) ∧ enumerate a.system.data f = q ↔
      ∃ n, ∃ (e : Fin n ↪ X) (p : Data (Fin n)), a.chart e p ∧
        ∃ i : UnsignedCode.Embedding q p, i.toEmbedding.trans e = f := by
  constructor
  · rintro ⟨hf,rfl⟩
    obtain ⟨n,e,p,h,sub⟩ := a.cover (univ.map f)
    obtain ⟨g,eq⟩ := factor sub
    exact ⟨n,e,p,h,a.embedding h g eq hf,eq⟩
  · rintro ⟨n,e,p,h,i,rfl⟩
    constructor
    · rw [← map_map]
      exact (a.part_map h _).mp i.image_part
    · rw [System.nested,a.enumerate_eq h]
      exact i.eq_pullback.symm

private theorem system_eq {s t : System X}
    (hp : s.data.part = t.data.part) (hg : s.data.grade = t.data.grade)
    (hr : s.data.row = t.data.row) : s = t := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,_,_,_⟩ := s
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,_,_,_⟩ := t
  dsimp only at hp hg hr
  cases hp
  cases hg
  cases hr
  rfl

/-- The system does not depend on any of the choices of containing charts. -/
theorem unique (t : System X)
    (ht : ∀ {n} {e : Fin n ↪ X} {p}, a.chart e p → enumerate t.data e = p) :
    t = a.system := by
  have same (B : Finset X) : t.data.part B = a.system.data.part B ∧
      t.data.grade B = a.system.data.grade B ∧ t.data.row B = a.system.data.row B := by
    obtain ⟨k,f,q,h,sub⟩ := a.cover B
    obtain ⟨C,_,rfl⟩ := subset_map_iff.mp sub
    have eq := (ht h).trans (a.enumerate_eq h).symm
    refine ⟨congrArg (fun d => d.part C) eq,congrArg (fun d => d.grade C) eq,?_⟩
    funext x
    by_cases hx : x ∈ C.map f
    · obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact congrArg (fun d => d.row C i) eq
    · rw [t.data.outside hx,a.system.data.outside hx]
  exact system_eq (funext fun B => (same B).1)
    (funext fun B => (same B).2.1) (funext fun B => (same B).2.2)

theorem existsUnique : ∃! s : System X,
    ∀ {n} {e : Fin n ↪ X} {p}, a.chart e p → enumerate s.data e = p :=
  ⟨a.system,fun h => a.enumerate_eq h,fun t ht => a.unique t ht⟩

omit [DecidableEq X] in
/-- A common comparison block suffices for agreement. Its embeddings
only need to identify points that coincide in X. -/
theorem agree_of_embeddings {f : Fin m ↪ X} {q : Data (Fin m)}
    {k : ℕ} {r : Data (Fin k)} (i : UnsignedCode.Embedding p r)
    (j : UnsignedCode.Embedding q r) (same : ∀ x y, e x = f y → i x = j y)
    (B : Finset (Fin n)) (C : Finset (Fin m)) (eq : B.map e = C.map f) :
    (p.part B ↔ q.part C) ∧ p.grade B = q.grade C ∧
      ∀ x ∈ B, ∀ y ∈ C, e x = f y → p.row B x = q.row C y := by
  have masks : B.map i.toEmbedding = C.map j.toEmbedding := by
    ext t
    constructor
    · intro ht
      obtain ⟨x,hx,rfl⟩ := mem_map.mp ht
      have h : e x ∈ C.map f := eq ▸ mem_map_of_mem e hx
      obtain ⟨y,hy,ey⟩ := mem_map.mp h
      exact mem_map.mpr ⟨y,hy,(same _ _ ey.symm).symm⟩
    · intro ht
      obtain ⟨y,hy,rfl⟩ := mem_map.mp ht
      have h : f y ∈ B.map e := eq.symm ▸ mem_map_of_mem f hy
      obtain ⟨x,hx,ex⟩ := mem_map.mp h
      exact mem_map.mpr ⟨x,hx,same _ _ ex⟩
  refine ⟨by rw [i.part,j.part,masks],by rw [← i.grade B,← j.grade C,masks],?_⟩
  intro x _ y _ xy
  rw [← i.row B x,← j.row C y,masks,same _ _ xy]

/-- Constructor for directed families of enumerated blocks, such as
the stages of an increasing chain. -/
def ofDirected
    (chart : ∀ {n : ℕ}, (Fin n ↪ X) → Data (Fin n) → Prop)
    (admitted : ∀ {n} {e : Fin n ↪ X} {p}, chart e p → Admissible p)
    (cover : ∀ B : Finset X, ∃ n, ∃ (e : Fin n ↪ X) (p : Data (Fin n)),
      chart e p ∧ B ⊆ univ.map e)
    (joint : ∀ {m n} {e : Fin m ↪ X} {f : Fin n ↪ X} {p q}, chart e p → chart f q →
      ∃ k, ∃ (g : Fin k ↪ X) (r : Data (Fin k))
        (i : UnsignedCode.Embedding p r) (j : UnsignedCode.Embedding q r),
          i.toEmbedding.trans g = e ∧ j.toEmbedding.trans g = f) : Atlas X where
  chart := chart
  admitted := admitted
  cover := cover
  agree := by
    intro m n e f p q he hf
    obtain ⟨k,g,r,i,j,rfl,rfl⟩ := joint he hf
    exact agree_of_embeddings i j (fun _ _ eq => g.injective eq)

end Atlas
end Unsigned

end VCSimpler.FO
