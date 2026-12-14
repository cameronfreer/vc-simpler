module

public import VCSimpler.FO.AuxiliaryScheduled

/-! # Scheduling from enumerated source blocks

The enumeration of each prescribed block may differ from the indexing
of the decoded block at that level. An onto block embedding supplies
the reindexing. Only actual edges at level one need to be scheduled.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.Survival

open FirstOrder FirstOrder.Language Finset UnsignedCode

variable {M X : Type} [lang.Structure M] [DecidableEq M] [DecidableEq X]
  {l : Laws M} {p : ℕ → M} {s : Unsigned.System X}

namespace Scheduled

omit [DecidableEq X] in
/-- Enumerating the level-one edges suffices, even if some singleton
vertices are not edges. A check uses only the first i+1 transitions. -/
theorem visit_of_edges (l : Laws M) (p : ℕ → M) (U : ℕ → Finset M) (e : ℕ → M)
    (cover : ∀ x, {x} ∈ edgesOn l.toLocalLaws 1 {x} → ∃ i, e i = x)
    (check : ∀ i (a : ℕ → Finset M), a 0 = {e i} →
      (∀ j ≤ i, Moves (j+1) (p (j+1)) (a j) (a (j+1))) →
      a i ∈ edgesOn l.toLocalLaws (i+1) (U i)) :
    ∀ r : Run p, ∃ i, r.edge i ∈ edgesOn l.toLocalLaws (i+1) (U i) := by
  intro r
  obtain ⟨x,_,eq⟩ := r.singleton l
  obtain ⟨a,ha,ea⟩ := r.follows.listed l
  have mem : {x} ∈ edgesOn l.toLocalLaws 1 {x} :=
    (mem_edgesOn _).mpr ⟨Subset.rfl,a,ha.1,ea.trans eq⟩
  obtain ⟨i,rfl⟩ := cover x mem
  exact ⟨i,check i r.edge eq (fun j _ => r.follows j (Nat.zero_le _))⟩

omit [lang.Structure M] [DecidableEq M] in
/-- The correspondence between an enumeration and an arbitrary decoding,
in the direction needed to label actual edges. -/
theorem relabel {m k : ℕ} (b : Fin m ↪ X) {q : Data (Fin k)}
    (hq : Admissible q) (f : UnsignedCode.Embedding (Unsigned.enumerate s.data b) q)
    (onto : Function.Surjective f) :
    ∃ e : Fin k ↪ X, Unsigned.enumerate s.data e = q ∧ ∀ a, e (f a) = b a := by
  obtain ⟨g,hg⟩ := f.inverse onto (hq.of_embedding f).laws
  refine ⟨g.toEmbedding.trans b,?_,fun a => congrArg b (hg a)⟩
  rw [s.nested]
  exact g.eq_pullback.symm

/-- Construct the schedule from isomorphic stage presentations. No choice
of inclusion embeddings between successive stages is required. -/
noncomputable def ofEmbeddings (l : Laws M) (p : ℕ → M) (s : Unsigned.System X)
    {d : ℕ → ℕ} (B : (i : ℕ) → Fin (d i) ↪ X)
    (U : ℕ → Finset M) (F : ∀ i, DecodedBlock l.toLocalLaws (i+1) (U i))
    (rep : ∀ i, UnsignedCode.Embedding (Unsigned.enumerate s.data (B i)) (F i).p)
    (onto : ∀ i, Function.Surjective (rep i))
    (exhaust : ∀ x, ∃ i a, B i a = x)
    (step : ∀ i a, ∃ b, B (i+1) b = B i a ∧
      Moves (i+1) (p (i+1)) ((F i).actual (rep i a)) ((F (i+1)).actual (rep (i+1) b)))
    (visit : ∀ r : Run p, ∃ i, r.edge i ∈ edgesOn l.toLocalLaws (i+1) (U i)) :
    Scheduled l p s := by
  choose label read eq using fun i =>
    relabel (s := s) (B i) (F i).admissible (rep i) (onto i)
  refine ⟨U,F,label,read,?_,?_,visit⟩
  · intro x
    obtain ⟨i,a,rfl⟩ := exhaust x
    exact ⟨i,rep i a,eq i a⟩
  · intro i u
    obtain ⟨a,rfl⟩ := onto i u
    obtain ⟨b,hb,move⟩ := step i a
    exact ⟨rep (i+1) b,by rw [eq,eq,hb],move⟩

/-- The scheduling and union result with all hypotheses in the original
coordinates, including the finite test on the edge due at stage i. -/
noncomputable def isoOfSchedule (l : Laws M) (c : l.order.Cofinal) {p : ℕ → M}
    [DecidableEq (Point l p)] (hp : MarkedPath p) (s : Unsigned.System X)
    {d : ℕ → ℕ} (B : (i : ℕ) → Fin (d i) ↪ X)
    (U : ℕ → Finset M) (F : ∀ i, DecodedBlock l.toLocalLaws (i+1) (U i))
    (rep : ∀ i, UnsignedCode.Embedding (Unsigned.enumerate s.data (B i)) (F i).p)
    (onto : ∀ i, Function.Surjective (rep i))
    (exhaust : ∀ x, ∃ i a, B i a = x)
    (step : ∀ i a, ∃ b, B (i+1) b = B i a ∧
      Moves (i+1) (p (i+1)) ((F i).actual (rep i a)) ((F (i+1)).actual (rep (i+1) b)))
    (e : ℕ → M) (cover : ∀ x, {x} ∈ edgesOn l.toLocalLaws 1 {x} → ∃ i, e i = x)
    (check : ∀ i (a : ℕ → Finset M), a 0 = {e i} →
      (∀ j ≤ i, Moves (j+1) (p (j+1)) (a j) (a (j+1))) →
      a i ∈ edgesOn l.toLocalLaws (i+1) (U i)) :
    Unsigned.System.Iso (system (l := l) c hp) s :=
  (ofEmbeddings l p s B U F rep onto exhaust step (visit_of_edges l p U e cover check)).iso c hp

end Scheduled
end VCSimpler.FO.Auxiliary.Survival
