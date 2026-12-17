module

public import VCSimpler.FO.AuxiliaryWeakLimitTips

/-! # Back-and-forth from the decoded centers to the graph

A move at a tip requests its owner, then uses the triangle extension axiom
to match both tips. The atomic type of the center tuple determines all
tests on it. Thus a graph move costs just one center move at every depth.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder HubFormulas CutLift TauCeti

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {m n : ℕ} {δ : Ordinal.{0}}

/-- The partial correspondence listed by two center tuples, allowing repetitions. -/
def centerPairs (a : Fin m → Center G) (b : Fin m → Center H)
    (x : Center G) (y : Center H) : Prop :=
  ∃ i, a i = x ∧ b i = y

variable {a : Fin m → Center G} {b : Fin m → Center H}
  {x : Fin n → V} {y : Fin n → W}

private theorem centerPairs_snoc (a : Fin m → Center G) (b : Fin m → Center H)
    (c : Center G) (d : Center H) :
    let S := centerPairs (Fin.snoc a c) (Fin.snoc b d)
    centerPairs a b ≤ S ∧ S c d := by
  constructor
  · rintro _ _ ⟨i, rfl, rfl⟩
    exact ⟨i.castSucc, by simp, by simp⟩
  · exact ⟨Fin.last m, by simp, by simp⟩

private theorem matched_snoc {R S : V → W → Prop} {u : V} {v : W}
    (h : ∀ i, R (x i) (y i)) (le : R ≤ S) (uv : S u v) :
    ∀ i, S (Fin.snoc (α := fun _ => V) x u i) (Fin.snoc (α := fun _ => W) y v i) := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa using uv
  | cast j => simpa using le _ _ (h j)

section Presentations

variable {L : Language.{0,0}} [L.IsRelational] [∀ k, Encodable (L.Relations k)]
  [L.Structure (Center G)] [L.Structure (Center H)]

/-- Reindex each signed test along the chosen positions of its centers. -/
private theorem centerPairs_compatible (h : SameAtomicType (L := L) a b) :
    Compatible (onCenters Subtype.val (reports L (Center G)))
      (onCenters Subtype.val (reports L (Center H))) (centerPairs a b) := by
  constructor
  · rintro _ _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩
    exact h.eq_iff i j
  intro k c d cd
  rw [onCenters_iff Subtype.val_injective, onCenters_iff Subtype.val_injective]
  unfold centerPairs at cd
  choose f hf hg using cd
  rw [← show a ∘ f = c from funext hf, ← show b ∘ f = d from funext hg]
  have step (r : TestIndices.Atom L) (e : r.size = k) :=
    h.rel_iff r.symbol (f ∘ Fin.castLE (r.arity_le_size.trans_eq e) ∘ r.pattern.slots)
  exact ⟨fun z r e => (step r e).symm.trans (z r e), fun z r e => (step r e).trans (z r e)⟩

/-- A finite match of tips closed under partners can be retained throughout
the back-and-forth on its centers. The played tuples can omit any of the
vertices of this match. -/
theorem graph_bf_of_presentations
    (g : Presents G Subtype.val (reports L (Center G)))
    (k : Presents H Subtype.val (reports L (Center H)))
    (h : BFEquiv (L := L) δ m a b) (p : Tips (centerPairs a b))
    (r : ∀ i, p.combined (x i) (y i)) :
    @BFEquiv lang _ V W (model G) (model H) δ n x y := by
  let := model G
  let := model H
  induction δ using Ordinal.limitRecOn generalizing m n with
  | zero =>
    have atom (i j : Fin n) :=
      p.atomic g.laws k.laws (centerPairs_compatible h.sameAtomicType) (r i) (r j)
    rw [BFEquiv.zero, sameAtomicType_iff]
    refine ⟨fun i j => (atom i j).1, ?_⟩
    intro ar sym f
    cases sym
    exact (atom (f 0) (f 1)).2
  | add_one δ ih =>
    obtain ⟨prev, forth, back⟩ := (BFEquiv.add_one δ a b).mp h
    rw [BFEquiv.add_one]
    refine ⟨ih prev p r, ?_, ?_⟩
    · intro u
      obtain ⟨c, req⟩ := p.request g.laws k.laws g.sound k.ext u
      obtain ⟨d, hd⟩ := forth c
      obtain ⟨le, hit⟩ := centerPairs_snoc a b c d
      obtain ⟨q, sub, v, uv⟩ := req le (centerPairs_compatible hd.sameAtomicType) ⟨d, hit⟩
      exact ⟨v, ih hd q (matched_snoc r sub uv)⟩
    · intro v
      obtain ⟨d, req⟩ := p.flip.request k.laws g.laws k.sound g.ext v
      obtain ⟨c, hc⟩ := back d
      obtain ⟨le, hit⟩ := centerPairs_snoc a b c d
      obtain ⟨q, sub, u, vu⟩ := req (fun i j => le j i)
        (centerPairs_compatible hc.sameAtomicType).flip ⟨c, hit⟩
      have sub' : p.combined ≤ q.flip.combined :=
        fun i j t => q.combined_flip.mpr (sub j i (p.combined_flip.mpr t))
      exact ⟨u, ih hc q.flip (matched_snoc r sub' (q.combined_flip.mpr vu))⟩
  | limit δ lim ih =>
    rw [BFEquiv.limit lim]
    exact fun β lt => ih β lt (h.mono lt.le) p r

end Presentations

variable (g : letI := model G; V ⊨ Auxiliary.graphTheory)
  (k : letI := model H; W ⊨ Auxiliary.graphTheory)

include g k

/-- In models of T, a matched diagram over decoded centers gives graph
agreement at the same depth, in particular at every depth `ω + δ`. -/
theorem graph_bf_of_decoded
    (h : @BFEquiv Auxiliary.lang _ (Center G) (Center H)
      (T2.decode Auxiliary.lang G) (T2.decode Auxiliary.lang H) δ m a b)
    (p : Tips (centerPairs a b)) (r : ∀ i, p.combined (x i) (y i)) :
    @BFEquiv lang _ V W (model G) (model H) δ n x y := by
  let := T2.decode Auxiliary.lang G
  let := T2.decode Auxiliary.lang H
  exact graph_bf_of_presentations (decode_model Auxiliary.theory G g).2
    (decode_model Auxiliary.theory H k).2 h p r

/-- In particular, no tips need to be fixed to compare center tuples. -/
theorem graph_bf_of_decode_bf
    (h : @BFEquiv Auxiliary.lang _ (Center G) (Center H)
      (T2.decode Auxiliary.lang G) (T2.decode Auxiliary.lang H) δ m a b) :
    @BFEquiv lang _ V W (model G) (model H) δ m (Subtype.val ∘ a) (Subtype.val ∘ b) :=
  graph_bf_of_decoded g k h (Tips.empty _)
    (fun i => .inl ⟨a i, b i, ⟨i, rfl, rfl⟩, rfl, rfl⟩)

/-- Empty-tuple agreement passes from the decoded structures to the graphs
without an ordinal shift. -/
theorem graph_bf_empty_of_decoded
    (h : @BFEquiv Auxiliary.lang _ (Center G) (Center H)
      (T2.decode Auxiliary.lang G) (T2.decode Auxiliary.lang H) δ 0 Fin.elim0 Fin.elim0) :
    @BFEquiv lang _ V W (model G) (model H) δ 0 Fin.elim0 Fin.elim0 :=
  graph_bf_of_decoded g k h (Tips.empty _) (fun i => Fin.elim0 i)

/-- A tuple completed to whole triangles is determined at depth `δ` by its
graph diagram and the depth-`δ` type of the centers at positions `j`.
Completeness on the left suffices since the diagram transports each triangle. -/
theorem graph_bf_of_complete {j : Fin m → Fin n}
    (cl : Auxiliary.PrimeModel.Complete G x j)
    (same : letI := model G
            letI := model H
            SameAtomicType (L := lang) x y)
    (ox : ∀ i, Owner G (x (j i))) (oy : ∀ i, Owner H (y (j i)))
    (h : @BFEquiv Auxiliary.lang _ (Center G) (Center H)
      (T2.decode Auxiliary.lang G) (T2.decode Auxiliary.lang H) δ m
      (fun i => ⟨x (j i), ox i⟩) (fun i => ⟨y (j i), oy i⟩)) :
    @BFEquiv lang _ V W (model G) (model H) δ n x y := by
  let := model G
  let := model H
  have edge (i l : Fin n) : G.Adj (x i) (x l) ↔ H.Adj (y i) (y l) :=
    same.rel_iff HubFormulas.adj ![i, l]
  let R (u : V) (v : W) :=
    ∃ i l s, Tri G (x (j l)) (x i) (x s) ∧ x i = u ∧ y i = v
  refine graph_bf_of_decoded g k h ⟨R, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
  · exact (Set.finite_range x).subset fun _ ⟨_, i, _, _, _, e, _⟩ => ⟨i, e⟩
  · exact (Set.finite_range y).subset fun _ ⟨_, i, _, _, _, _, e⟩ => ⟨i, e⟩
  · rintro _ ⟨_, i, l, s, t, rfl, rfl⟩
    exact ⟨_, x s, ox l, t, y s, s, l, i, t.flip, rfl, rfl⟩
  · rintro _ ⟨_, i, l, s, t, rfl, rfl⟩
    exact ⟨_, y s, oy l, ⟨(edge _ _).mp t.1, (edge _ _).mp t.2.1, (edge _ _).mp t.2.2⟩,
      x s, s, l, i, t.flip, rfl, rfl⟩
  · rintro _ _ ⟨i, l, s, t, rfl, rfl⟩
    exact ⟨⟨_, ox l⟩, ⟨_, oy l⟩, ⟨l, rfl, rfl⟩, t.1, (edge _ _).mp t.1⟩
  · rintro _ _ _ _ ⟨i, _, _, _, rfl, rfl⟩ ⟨l, _, _, _, rfl, rfl⟩
    exact ⟨same.eq_iff i l, edge i l⟩
  · intro i
    rcases cl i with ⟨l, e⟩ | ⟨l, s, t⟩
    · exact .inl ⟨⟨_, ox l⟩, ⟨_, oy l⟩, ⟨l, rfl, rfl⟩, e.symm, (same.eq_iff _ _).mp e.symm⟩
    · exact .inr ⟨i, l, s, t, rfl, rfl⟩

end VCSimpler.FO.TriangleGraph.Wide
