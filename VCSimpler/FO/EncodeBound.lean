module

public import VCSimpler.FO.DecodeRank
public import VCSimpler.FO.EncodeRank
public import VCSimpler.FO.GraphInternalRank

/-! # Bounding graph ranks by ranks on the decoded centers

Prepending the uniquely defined owners and partners of a tuple preserves
its back-and-forth depth from ω onwards. The initial ω suffices for both
completion and decoding. We bound each tuple's orbit rank before taking
suprema, so the internal rank bound applies also at successors.
-/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.Wide

open FirstOrder FirstOrder.Language HubFormulas Ordinal TauCeti CutLift

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {m n : ℕ} {δ : Ordinal.{0}}

section Definable

variable [lang.Structure V] [lang.Structure W]
  {x : Fin n → V} {y : Fin n → W} {a : Fin m → V} {b : Fin m → W}
  {φ : lang.Formula (Fin n ⊕ Fin m)}

private theorem realize_prepend (ha : ∀ u, φ.Realize (Sum.elim x u) ↔ u = a)
    (ψ : lang.Formula (Fin (m + n))) :
    (Formula.iExs (Fin m) (φ ⊓ Formula.relabel (Fin.append Sum.inr Sum.inl) ψ)).Realize x ↔
      ψ.Realize (Fin.append a x) := by
  simp only [Formula.realize_iExs, Formula.realize_inf, ha, exists_eq_left,
    Formula.realize_relabel, Fin.comp_append]
  rfl

private theorem defines_snoc (ha : ∀ u, φ.Realize (Sum.elim x u) ↔ u = a) (v : V) :
    ∀ u, (Formula.relabel (Sum.map Fin.castSucc id) φ).Realize
      (Sum.elim (Fin.snoc x v) u) ↔ u = a := by
  intro u
  have e : Sum.elim (Fin.snoc (α := fun _ => V) x v) u ∘ Sum.map Fin.castSucc id =
      Sum.elim x u := by
    funext i
    cases i <;> simp
  rw [Formula.realize_relabel, e, ha]

/-- Prepending coordinates uniquely defined by the same first-order formula
preserves every graph depth of the form `ω + δ`. -/
theorem graph_bf_prepend_defined (ha : ∀ u, φ.Realize (Sum.elim x u) ↔ u = a)
    (hb : ∀ u, φ.Realize (Sum.elim y u) ↔ u = b)
    (h : BFEquiv (L := lang) (ω + δ) n x y) :
    BFEquiv (L := lang) (ω + δ) (m + n) (Fin.append a x) (Fin.append b y) := by
  induction δ using Ordinal.limitRecOn generalizing n with
  | zero =>
    rw [add_zero] at h ⊢
    apply graph_bf_omega
    intro ψ
    exact (realize_prepend ha ψ).symm.trans
      ((graph_bf_omega_iff.mp h _).trans (realize_prepend hb ψ))
  | add_one δ ih =>
    rw [← add_assoc, BFEquiv.add_one] at h ⊢
    refine ⟨ih ha hb h.1, ?_, ?_⟩
    · intro u
      obtain ⟨v, hv⟩ := h.2.1 u
      refine ⟨v, ?_⟩
      simpa only [Fin.append_snoc] using! ih (defines_snoc ha u) (defines_snoc hb v) hv
    · intro v
      obtain ⟨u, hu⟩ := h.2.2 v
      refine ⟨u, ?_⟩
      simpa only [Fin.append_snoc] using! ih (defines_snoc ha u) (defines_snoc hb v) hu
  | limit δ lim ih =>
    rw [BFEquiv.limit (isSuccLimit_add ω lim)]
    intro β lt
    obtain ⟨γ, hγ, le⟩ := (Ordinal.lt_add_iff lim.ne_bot).mp lt
    exact (ih γ hγ ha hb (h.mono (add_le_add le_rfl hγ.le))).mono le

end Definable

/-- The first block names the owners and the second names the partners.
An entry which is itself a center is repeated in both blocks. -/
private noncomputable def completion (n : ℕ) : lang.Formula (Fin n ⊕ Fin (n + n)) :=
  Formula.iInf fun i : Fin n =>
    let o := Sum.inr (α := Fin n) (i.castAdd n)
    let z := Sum.inr (α := Fin n) (Fin.natAdd n i)
    T2.center o ⊓ ((HubFormulas.eq (.inl i) o ⊓ HubFormulas.eq z o) ⊔ triangle o (.inl i) z)

private def ownerPos (i : Fin n) : Fin (n + n + n) := (i.castAdd n).castAdd n

theorem exists_owners (l : Laws G) (x : Fin n → V) :
    ∃ a : Fin n → Center G, ∀ i, x i = (a i).val ∨ G.Adj (a i).val (x i) := by
  apply Classical.axiomOfChoice (r := fun i (o : Center G) => x i = o.val ∨ G.Adj o.val (x i))
  intro i
  by_cases h : Owner G (x i)
  · exact ⟨⟨_, h⟩, .inl rfl⟩
  obtain ⟨o, z, ho, t⟩ := (tip_iff l _).mpr h
  exact ⟨⟨o, ho⟩, .inr t.1⟩

private theorem complete_over (l : Laws G) (x : Fin n → V) (a : Fin n → Center G)
    (ha : ∀ i, x i = (a i).val ∨ G.Adj (a i).val (x i)) :
    letI := model G
    ∃ w : Fin (n + n) → V, (∀ u, (completion n).Realize (Sum.elim x u) ↔ u = w) ∧
      Fin.append w x ∘ ownerPos = Subtype.val ∘ a ∧
      Auxiliary.PrimeModel.Complete G (Fin.append w x) ownerPos := by
  let := model G
  let o := Subtype.val ∘ a
  have own (i) : Owner G (o i) := (a i).property
  have locate (i) : ∃ z, (x i = o i ∧ z = o i) ∨ Tri G (o i) (x i) z := by
    rcases ha i with e | adj
    · exact ⟨o i, .inl ⟨e, rfl⟩⟩
    obtain ⟨z, t⟩ := l.incident (own i) adj
    exact ⟨z, .inr t⟩
  choose z hz using locate
  refine ⟨Fin.append o z, ?_, ?_, ?_⟩
  · intro u
    simp only [completion, Formula.realize_iInf, Formula.realize_inf, Formula.realize_sup,
      T2.realize_center, HubFormulas.realize_eq, T1.realize_tri, Sum.elim_inl, Sum.elim_inr]
    refine ⟨fun hu => ?_, ?_⟩
    · have pair (i : Fin n) : u (i.castAdd n) = o i ∧ u (Fin.natAdd n i) = z i := by
        obtain ⟨hp, h⟩ := hu i
        rcases hz i with ⟨e, f⟩ | t <;> rcases h with ⟨c, d⟩ | s
        · exact ⟨c.symm.trans e, d.trans (c.symm.trans (e.trans f.symm))⟩
        · exact (owners_nonadjacent l hp (e.symm ▸ own i) s.1).elim
        · exact (owners_nonadjacent l (own i) (c.symm ▸ hp) t.1).elim
        · have e := owner_unique l (own i) hp t.1 s.1
          rw [e] at s
          exact ⟨e, (fibre_matching l (own i) t.1).unique s.2 t.2⟩
      funext i
      cases i using Fin.addCases with
      | left j => simpa only [Fin.append_left] using (pair j).1
      | right j => simpa only [Fin.append_right] using (pair j).2
    · rintro rfl i
      simpa only [Fin.append_left, Fin.append_right] using And.intro (own i) (hz i)
  · funext i
    simp [ownerPos, o]
  · intro i
    cases i using Fin.addCases with
    | left j =>
      cases j using Fin.addCases with
      | left r => exact .inl ⟨r, rfl⟩
      | right r =>
        rcases hz r with e | t
        · exact .inl ⟨r, by simpa only [ownerPos, Fin.append_left, Fin.append_right] using e.2⟩
        · exact .inr ⟨r, Fin.natAdd (n + n) r,
            by simpa only [ownerPos, Fin.append_left, Fin.append_right] using t.flip⟩
    | right r =>
      rcases hz r with e | t
      · exact .inl ⟨r, by simpa only [ownerPos, Fin.append_left, Fin.append_right] using e.1⟩
      · exact .inr ⟨r, (Fin.natAdd n r).castAdd n,
          by simpa only [ownerPos, Fin.append_left, Fin.append_right] using t⟩

variable (g : letI := model G; V ⊨ Auxiliary.graphTheory)

include g

/-- An upgrade of the decoded match on the owners also upgrades the original
vertices. Only the initial `ω` of graph depth is needed to recover the
whole triangle diagram and interpret the auxiliary relations. -/
theorem graph_bf_of_owner_upgrade (k : letI := model H; W ⊨ Auxiliary.graphTheory)
    {x : Fin n → V} {y : Fin n → W} {a : Fin n → Center G} {b : Fin n → Center H}
    (ha : ∀ i, x i = (a i).val ∨ G.Adj (a i).val (x i))
    (hb : ∀ i, y i = (b i).val ∨ H.Adj (b i).val (y i))
    (h : @BFEquiv lang _ V W (model G) (model H) (ω + δ) n x y)
    {β : Ordinal.{0}}
    (upgrade : letI := T2.decode Auxiliary.lang G
               letI := T2.decode Auxiliary.lang H
               BFEquiv (L := Auxiliary.lang) δ n a b → BFEquiv (L := Auxiliary.lang) β n a b) :
    @BFEquiv lang _ V W (model G) (model H) β n x y := by
  let := model G
  let := model H
  let := T2.decode Auxiliary.lang G
  let := T2.decode Auxiliary.lang H
  obtain ⟨u, hu, eu, cl⟩ := complete_over (decode_model Auxiliary.theory G g).2.laws x a ha
  obtain ⟨v, hv, ev, _⟩ := complete_over (decode_model Auxiliary.theory H k).2.laws y b hb
  have full := graph_bf_prepend_defined hu hv h
  have centers := full.comp (ownerPos (n := n))
  rw [eu, ev] at centers
  have high := upgrade (decode_bf_of_graph_bf centers)
  have ox (i) : Owner G (Fin.append u x (ownerPos i)) :=
    (congrArg (Owner G) (congrFun eu i)).mpr (a i).property
  have oy (i) : Owner H (Fin.append v y (ownerPos i)) :=
    (congrArg (Owner H) (congrFun ev i)).mpr (b i).property
  have ea : (fun i => (⟨_, ox i⟩ : Center G)) = a :=
    funext fun i => Subtype.ext (congrFun eu i)
  have eb : (fun i => (⟨_, oy i⟩ : Center H)) = b :=
    funext fun i => Subtype.ext (congrFun ev i)
  rw [← ea, ← eb] at high
  have lifted := graph_bf_of_complete g k cl full.sameAtomicType ox oy high
  simpa only [Function.comp_def, Fin.append_right] using lifted.comp (Fin.natAdd (n + n))

/-- Owners are uniformly definable. Taking them coordinatewise preserves the
*full* graph depth above ω, before interpreting the auxiliary language. -/
theorem graph_bf_owners (k : letI := model H; W ⊨ Auxiliary.graphTheory)
    {x : Fin n → V} {y : Fin n → W} {a : Fin n → Center G} {b : Fin n → Center H}
    (ha : ∀ i, x i = (a i).val ∨ G.Adj (a i).val (x i))
    (hb : ∀ i, y i = (b i).val ∨ H.Adj (b i).val (y i))
    (h : @BFEquiv lang _ V W (model G) (model H) (ω + δ) n x y) :
    @BFEquiv lang _ V W (model G) (model H) (ω + δ) n (Subtype.val ∘ a) (Subtype.val ∘ b) := by
  let := model G
  let := model H
  obtain ⟨_,hu,eu,_⟩ := complete_over (decode_model Auxiliary.theory G g).2.laws x a ha
  obtain ⟨_,hv,ev,_⟩ := complete_over (decode_model Auxiliary.theory H k).2.laws y b hb
  have centers := (graph_bf_prepend_defined hu hv h).comp (ownerPos (n := n))
  rwa [eu,ev] at centers

/-- To bound a graph tuple's rank it suffices to identify the orbit of its
owners at that very depth in the graph. -/
theorem graph_orbitRank_le_of_owner_match (x : Fin n → V) (a : Fin n → Center G)
    (ha : ∀ i, x i = (a i).val ∨ G.Adj (a i).val (x i))
    (extend : letI := T2.decode Auxiliary.lang G
              ∀ b : Fin n → Center G, @BFEquiv lang _ V V (model G) (model G) (ω + δ) n
                (Subtype.val ∘ a) (Subtype.val ∘ b) → ∃ e : Center G ≃[Auxiliary.lang] Center G,
                  e ∘ a = b) :
    letI := model G
    orbitRank (L := lang) x ≤ ω + δ := by
  let := model G
  let := T2.decode Auxiliary.lang G
  apply orbitRank_le
  rw [mem_orbitStable_iff]
  intro y h β
  obtain ⟨b,hb⟩ := exists_owners (decode_model Auxiliary.theory G g).2.laws y
  obtain ⟨e,eq⟩ := extend b (graph_bf_owners g g ha hb h)
  apply graph_bf_of_owner_upgrade g g ha hb h
  intro _
  rw [← eq]
  exact e.bfEquiv β a

/-- A graph tuple costs at most an initial `ω` beyond the orbit rank of
the tuple obtained by replacing each tip by its owner. -/
theorem graph_orbitRank_le_omega_add_decode (x : Fin n → V) (a : Fin n → Center G)
    (ha : ∀ i, x i = (a i).val ∨ G.Adj (a i).val (x i)) :
    letI := model G
    letI := T2.decode Auxiliary.lang G
    orbitRank (L := lang) x ≤ ω + orbitRank (L := Auxiliary.lang) a := by
  let := model G
  let := T2.decode Auxiliary.lang G
  apply orbitRank_le
  rw [mem_orbitStable_iff]
  intro y h β
  obtain ⟨b, hb⟩ := exists_owners (decode_model Auxiliary.theory G g).2.laws y
  have stable := (mem_orbitStable_iff ..).mp (orbitRank_mem_orbitStable (L := Auxiliary.lang) a)
  exact graph_bf_of_owner_upgrade g g ha hb h (fun eq => stable b eq β)

/-- Completing the tuples incurs no further cost in the stabilization bound. -/
theorem processRank_le_omega_add_decode_rank :
    letI := T2.decode Auxiliary.lang G
    processRank G ≤ ω + selfStabilizationOrdinal (L := Auxiliary.lang) (Center G) := by
  let := model G
  let := T2.decode Auxiliary.lang G
  rw [processRank, selfStabilizationOrdinal_eq_iSup_orbitRank]
  apply Ordinal.iSup_le
  rintro ⟨n, x⟩
  obtain ⟨a, ha⟩ := exists_owners (decode_model Auxiliary.theory G g).2.laws x
  exact (graph_orbitRank_le_omega_add_decode g x a ha).trans
    (add_le_add le_rfl (orbitRank_le_selfStabilizationOrdinal a))

/-- Bounding each tuple separately works for every decoded internal rank. -/
theorem graphInternalRank_le_omega_add_decode_internalRank :
    letI := T2.decode Auxiliary.lang G
    graphInternalRank G ≤ ω + internalScottRank (L := Auxiliary.lang) (Center G) := by
  let := model G
  let := T2.decode Auxiliary.lang G
  rw [graphInternalRank, internalScottRank_le_iff]
  intro n x
  obtain ⟨a, ha⟩ := exists_owners (decode_model Auxiliary.theory G g).2.laws x
  exact (graph_orbitRank_le_omega_add_decode g x a ha).trans_lt
    ((add_lt_add_iff_left ω).mpr (orbitRank_lt_internalScottRank a))

end VCSimpler.FO.TriangleGraph.Wide
