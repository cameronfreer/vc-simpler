module

public import VCSimpler.FO.AuxiliaryRunIso

/-! # Invariance of the finite readings

An isomorphism transports the whole decoded table, including the
multiplicities of the vertices missing each subblock. Thus the transported
enumeration reads exactly the same table at every later level.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival.Transport

open FirstOrder FirstOrder.Language Finset UnsignedCode

variable {M N : Type} [lang.Structure M] [lang.Structure N]
  [DecidableEq M] [DecidableEq N] (e : M ≃[lang] N)
  {l : LocalLaws M} (m : LocalLaws N)
  {p : ℕ → M} {n : ℕ} [NeZero n] {U A : Finset M}

theorem edge (h : A ∈ edgesOn l n U) :
    mapSet e A ∈ edgesOn m n (mapSet e U) := by
  obtain ⟨sub,a,ha,rfl⟩ := (mem_edgesOn l).mp h
  refine (mem_edgesOn m).mpr ⟨map_subset_map.mpr sub,e ∘ a,?_,list_map e a⟩
  unfold MapClause.EdgeAt
  rw [← value e l.order m.order]
  exact (row e (fun _ : Fin n => a) _ _).mpr ha

omit [DecidableEq M] [DecidableEq N] in
theorem back (U : Finset M) : mapSet e.symm (mapSet e U) = U :=
  e.toEquiv.finsetCongr.symm_apply_apply U

def edges (l : LocalLaws M) (U : Finset M) :
    ↥(edgesOn l n U) ≃ ↥(edgesOn m n (mapSet e U)) where
  toFun A := ⟨_,edge e m A.property⟩
  invFun A := ⟨mapSet e.symm A.val,by
    have h := edge e.symm l A.property
    rw [back] at h
    exact h⟩
  left_inv A := Subtype.ext (back e A.val)
  right_inv A := Subtype.ext (back e.symm A.val)

theorem union {k : ℕ} (B : Finset (Fin k)) (f : Fin k → Finset M) :
    B.biUnion (fun i => mapSet e (f i)) = mapSet e (B.biUnion f) := by
  ext y
  simp only [mem_biUnion,mapSet,mem_map_equiv]

def decoding (D : DecodedBlock l n U) : DecodedBlock m n (mapSet e U) where
  k := D.k
  bound := D.bound
  p := D.p
  admissible := D.admissible
  edge := D.edge.trans (edges e m l U)
  part B := by
    change D.p.part B ↔ ∀ i, mapSet e (D.edge i).val ⊆
      B.biUnion (fun j => mapSet e (D.edge j).val) → i ∈ B
    rw [union e B (fun j => (D.edge j).val)]
    simp only [mapSet,map_subset_map,D.part]
  size B h := by
    change (B.biUnion (fun j => mapSet e (D.edge j).val)).card = _
    rw [union e B (fun j => (D.edge j).val),mapSet,card_map]
    exact D.size B h
  read b a h u v := by
    let a' := fun i => e.symm ∘ a i
    have lift (i) : univ.image (a' i) = (D.edge (b i)).val := by
      rw [show a' i = e.symm ∘ a i from rfl,list_map,h i]
      exact back e _
    obtain ⟨x,rfl⟩ := e.bijective.2 u
    obtain ⟨y,rfl⟩ := e.bijective.2 v
    have eq : (fun i => e ∘ a' i) = a := by
      funext i j
      exact e.apply_symm_apply _
    have test := row e a' x y
    rw [eq] at test
    rw [test,D.read b a' lift,← value e l.order m.order,← value e l.order m.order]
    simp only [e.bijective.1.eq_iff]

variable {L : Laws M} (K : Laws N) {k : ℕ}

theorem reads {r : Fin k → Run p} {q : Data (Fin k)} {i : ℕ} (h : Reads L r q i) :
    Reads K (run e ∘ r) q i := by
  obtain ⟨W,D,g,onto,hg⟩ := h
  exact ⟨_,decoding e K.toLocalLaws D,g,onto,fun x => congrArg (mapSet e) (hg x)⟩

theorem chart {f : Fin k ↪ Point L p} {q : Data (Fin k)} (h : Chart f q) :
    Chart (f.trans (points e L K).toEmbedding) q := by
  obtain ⟨adm,r,hr,i,hi⟩ := h
  exact ⟨adm,run e ∘ r,fun x => congrArg (points e L K) (hr x),i,
    fun j hj => reads e K (hi j hj)⟩

end VCSimpler.FO.Auxiliary.Survival.Transport
