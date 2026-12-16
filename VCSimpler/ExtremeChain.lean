module

public import VCSimpler.ProcessCount

/-! # Reading the attachment order from closed charts

Removing the newest point of an enlarged chart leaves a closed set. Closed
subsets containing that point are therefore linearly ordered. In the limit,
an infinite set of older points lets us detect which of two new points came
first by testing membership in finite closed sets.
-/

@[expose] public section

namespace VCSimpler.UncountableModel

open Chart Set Reading Coding

/-- The closed subsets through a removable point form a chain. -/
theorem extreme_chain {n} (p : Tables (Fin n)) (i : Fin n)
    (extreme : p.closed (Finset.univ.erase i)) {A B}
    (a : p.closed A) (b : p.closed B) (ia : i ∈ A) (ib : i ∈ B) :
    A ⊆ B ∨ B ⊆ A := by
  suffices go : ∀ U, p.closed U → A ⊆ U → B ⊆ U → A ⊆ B ∨ B ⊆ A from
    go _ p.univ_closed (Finset.subset_univ _) (Finset.subset_univ _)
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hu au bu
    by_cases ua : U ⊆ A
    · exact .inr (bu.trans ua)
    by_cases ub : U ⊆ B
    · exact .inl (au.trans ub)
    have iu := au ia
    have size : 1 < U.card := by
      by_contra! le
      exact ua fun j hj => (Finset.card_le_one.mp le i iu j hj) ▸ ia
    obtain ⟨C,D,cu,du,hc,hd,_,nc,nd,cover⟩ : Splits p.closed U := p.binary hu size
    have closed : p.closed (U.erase i) := by
      rw [show U.erase i = U ∩ Finset.univ.erase i by ext; simp [and_comm]]
      exact p.inter_closed hu extreme
    have step (C D : Finset (Fin n)) (nc : C.card + 1 = U.card)
        (nd : D.card + 1 = U.card) (du : D ⊆ U) (hd : p.closed D)
        (aa : A ⊆ C ∨ A ⊆ D) (bb : B ⊆ C ∨ B ⊆ D) (le : U.erase i ⊆ C) :
        A ⊆ B ∨ B ⊆ A := by
      have eq := Finset.eq_of_subset_of_card_le le
        (Nat.le_of_succ_le_succ (nc.trans (Finset.card_erase_add_one iu).symm).le)
      have miss : i ∉ C := eq ▸ Finset.notMem_erase i U
      apply ih D (Finset.ssubset_iff_subset_ne.mpr ⟨du,fun e => by subst D; omega⟩) hd
      · exact aa.resolve_left fun h => miss (h ia)
      · exact bb.resolve_left fun h => miss (h ib)
    have ca := cover A a ⟨au,ua⟩
    have cb := cover B b ⟨bu,ub⟩
    exact (cover _ closed (Finset.erase_ssubset iu)).elim
      (step C D nc nd du hd ca cb) (step D C nd nc cu hc ca.symm cb.symm)

variable {w : Height} {X : Type} {K : ℕ∞} {S : Set (Node w X K)}

namespace Node.Extra

variable {A : Node w X K} {x : X}

theorem old_or_last (E : A.Extra x) {t} (h : t ∈ range E.node.pt) :
    t ∈ range A.pt ∨ t = x := by
  obtain ⟨i,rfl⟩ := h
  induction i using Fin.addCases with
  | left i => exact .inl ⟨i,(Fin.append_left A.pt (fun _ : Fin 1 => x) i).symm⟩
  | right j => exact .inr (Fin.append_right A.pt (fun _ : Fin 1 => x) j)

theorem extreme (E : A.Extra x) {i} (hi : E.node.pt i = x) :
    E.node.c.tables.closed (Finset.univ.erase i) := by
  have eq : Finset.univ.erase i = Finset.univ.map (Fin.castAddEmb (n := A.n) 1) := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
      rintro rfl
      exact E.fresh ⟨k,(Fin.append_left A.pt (fun _ : Fin 1 => x) k).symm.trans hi⟩
    · have h := Finset.card_erase_of_mem (Finset.mem_univ i)
      refine h.le.trans ?_
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_map]
      exact le_rfl
  rw [eq]
  exact (E.emb.closed _).mp A.c.tables.univ_closed

end Node.Extra

namespace Complete

variable {need : Prop} (u : Complete S need)

theorem names_node {A : Node w X K} (ha : A ∈ S) :
    @Names X u.structureOn A.n A.c.base A.pt := by
  exact (u.names_at ha A.c.base id).mpr
    ⟨Function.injective_id,by simp,by simp,by simp⟩

variable [Infinite X]

theorem trace {A : Node w X K} (ha : A ∈ S) {n} {a : BaseChart n} {xs}
    (hn : @Names X u.structureOn n a xs) :
    A.c.tables.closed (indices A.pt (range xs)) := by
  let := u.structureOn
  let c : Context w.ξ u.label := ⟨_,A.c,A.pt,u.names_node ha,u.label_at ha⟩
  let d : Context w.ξ u.label := ⟨_,u.lawful.namedChart a xs hn,xs,hn,fun _ => rfl⟩
  exact c.inter_closed u.lawful d

/-- In a chart extended by y, a named set through y and a point outside
R must contain the entire trace of R, provided R also goes through y. -/
theorem forces {A R : Node w X K} {y t x : X} (E : A.Extra y) (he : E.node ∈ S)
    (hr : R ∈ S) (yr : y ∈ range R.pt) (xr : x ∈ range R.pt) (tr : t ∉ range R.pt)
    (te : t ∈ range E.node.pt) (xe : x ∈ range E.node.pt)
    {n} {a : BaseChart n} {xs : Fin n → X} (hn : @Names X u.structureOn n a xs)
    (yn : y ∈ range xs) (tn : t ∈ range xs) : x ∈ range xs := by
  obtain ⟨i,hi⟩ := E.last
  obtain ⟨j,rfl⟩ := te
  obtain ⟨k,rfl⟩ := xe
  rcases extreme_chain _ _ (E.extreme hi) (u.trace he (u.names_node hr)) (u.trace he hn)
      (mem_indices.mpr (hi.symm ▸ yr)) (mem_indices.mpr (hi.symm ▸ yn)) with h | h
  · exact mem_indices.mp (h (mem_indices.mpr xr))
  · exact (tr (mem_indices.mp (h (mem_indices.mpr tn)))).elim

end Complete
end VCSimpler.UncountableModel
