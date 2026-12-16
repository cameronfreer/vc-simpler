module

public import VCSimpler.ColorCoding
public import VCSimpler.SpectrumUpper
public import VCSimpler.TowerRigidity
public import VCSimpler.TotalCount

/-! # Maximal isomorphism spectra inside individual Scott classes

The quotient here is by actual isomorphism on a fixed carrier of size ℵ₁.
Potential isomorphism specifies the Scott class in which we take that
quotient. No cardinal arithmetic assumption is needed.

At each countable ordinal insert one new point. Some positions meet
extension requests, while others record bits as singleton colors. Both
kinds of requests recur unboundedly often. Two facts make the code survive
arbitrary changes of presentation.

* If i < j then for all but finitely many k < j every closed chart
  containing k and j contains i. For i > j a chart omitting i is already
  present when j is inserted. Thus an infinite countable set of early
  points recovers the order on a tail. Every isomorphism eventually fixes
  the positions, and hence preserves the code.
* When the stage is uncountable, every point forms closed pairs with
  arbitrarily late points. Each such later point has at most one earlier
  partner. Thus an automorphism fixing a tail fixes all the points.
-/

@[expose] public section

namespace VCSimpler.Scott

open TauCeti Ordinal Cardinal FirstOrder FirstOrder.Language UncountableModel Reading Reading.Context

universe u

variable {X : Type}

/-- Presentations on X of models of the original finite-profile sentence. -/
def ModelsSentence (s : chartLanguage.Structure X) : Prop :=
  @SentenceInf.Realize _ _ Coding.sentence X s

/-- Restrict the presentations to the potential-isomorphism class of M. -/
def InScottClass (M : Model.{u}) (s : chartLanguage.Structure X) : Prop :=
  ModelsSentence s ∧ @PotentialIso chartLanguage X M.carrier s M.str

/-- Every automorphism of the chart structure fixes every point. -/
def Rigid (s : chartLanguage.Structure X) : Prop :=
  ∀ (f : @Language.Equiv chartLanguage X X s s) (x : X), f x = x

def RigidInClass (M : Model.{u}) (s : chartLanguage.Structure X) : Prop :=
  InScottClass M s ∧ Rigid s

theorem maximal_of_generic (hX : #X = ℵ₁) (w : Stage) (K : ℕ∞)
    (P : chartLanguage.Structure X → Prop)
    (accept : ∀ (e : Tower.Index ≃ X) (H : Tower.History w e K) (U : Complete H.family),
      P U.structureOn) :
    #(IsoClasses P) = 2 ^ ℵ₁ := by
  have : Infinite X := infinite_iff.mpr (aleph0_lt_aleph_one.le.trans_eq hX.symm)
  obtain ⟨d⟩ := Cardinal.eq.mp (show #first.ToType = #X by simp [hX, first])
  let e := (Ordinal.ToType.mk (o := first)).toEquiv.trans d
  obtain ⟨H,U,sep⟩ := Tower.coded_histories w e K
  exact mk_isoClasses_eq hX P (fun s => (U s).structureOn) (fun s => accept e (H s) (U s)) sep

/-- At any positive stage below ω₂ the generic class for each bound
has the maximum possible number of isomorphism types in size ℵ₁. -/
theorem maximal_generic_class (hX : #X = ℵ₁) (w : Stage) (M : Model.{u})
    {l : M.carrier → Stamp} {K : ℕ∞} (r : Receiver w.ξ l)
    (g : ExactAbove l ∅ (boundedClass w.ξ K)) :
    #(IsoClasses (InScottClass (X := X) M)) = 2 ^ ℵ₁ := by
  have : Infinite X := infinite_iff.mpr (aleph0_lt_aleph_one.le.trans_eq hX.symm)
  refine maximal_of_generic hX w K _ (fun _ _ U => ?_)
  let := U.structureOn
  exact ⟨(sampleOfComplete U).X.sat, potential_of_exact_empty U.lawful r.1 U.generic g⟩

/-- The generic witnesses can all be chosen rigid once the stage is
uncountable. The representative M may itself have automorphisms. -/
theorem maximal_rigid_generic (hX : #X = ℵ₁) (w : Stage) (big : first ≤ w.ξ)
    (M : Model.{u}) {l : M.carrier → Stamp} {K : ℕ∞} (r : Receiver w.ξ l)
    (g : ExactAbove l ∅ (boundedClass w.ξ K)) :
    #(IsoClasses (RigidInClass (X := X) M)) = 2 ^ ℵ₁ := by
  have : Infinite X := infinite_iff.mpr (aleph0_lt_aleph_one.le.trans_eq hX.symm)
  refine maximal_of_generic hX w K _ (fun _ _ U => ?_)
  let := U.structureOn
  exact ⟨⟨(sampleOfComplete U).X.sat, potential_of_exact_empty U.lawful r.1 U.generic g⟩,
    Tower.History.rigid U big⟩

/-- At cuts closed under addition of ω every class at the cut is generic. -/
theorem maximal_at_cut (hX : #X = ℵ₁) (w : Stage) (lim : Order.IsSuccLimit w.ξ)
    (closed : ∀ α < w.ξ, α + ω < w.ξ)
    (M : Model.{u}) (h : processRank M.carrier = Ordinal.lift.{u} w.ξ) :
    #(IsoClasses (InScottClass (X := X) M)) = 2 ^ ℵ₁ := by
  obtain ⟨_,r,g⟩ := (rank_eq_cut_iff lim closed M.base).mp h
  exact maximal_generic_class hX w M r g

/-- Every Scott class of process rank ω₁ contains exactly 2^ℵ₁
nonisomorphic models of cardinality ℵ₁, including the unbounded class. -/
theorem maximal_process_class (hX : #X = ℵ₁) (M : Model.{u}) (h : AtProcess M) :
    #(IsoClasses (InScottClass (X := X) M)) = 2 ^ ℵ₁ := by
  obtain ⟨_,r⟩ := (process_ge_iff M.base).mp h.ge
  exact maximal_generic_class hX ⟨first,omega_pos 1,omega_lt_omega.mpr one_lt_two⟩ M r
    (generic_of_process h r)

/-- Each process-rank-ω₁ class already reaches the maximum on rigid models. -/
theorem maximal_rigid_process_class (hX : #X = ℵ₁) (M : Model.{u}) (h : AtProcess M) :
    #(IsoClasses (RigidInClass (X := X) M)) = 2 ^ ℵ₁ := by
  obtain ⟨_,r⟩ := (process_ge_iff M.base).mp h.ge
  exact maximal_rigid_generic hX ⟨first,omega_pos 1,omega_lt_omega.mpr one_lt_two⟩
    le_rfl M r (generic_of_process h r)

/-- The same count indexed directly by K in ℕ ∪ {∞}. In particular this
gives witnesses for every code without first choosing a representative. -/
theorem maximal_rigid_at_code (hX : #X = ℵ₁) (K : ℕ∞) :
    #(IsoClasses (fun s : chartLanguage.Structure X => Rigid s ∧
      ∃ p : ModelsSentence s, ∃ r : AtProcess ⟨X,s,p⟩,
        processCode (⟦⟨⟨X,s,p⟩,r⟩⟧ : Classes AtProcess) = K)) = 2 ^ ℵ₁ := by
  have : Infinite X := infinite_iff.mpr (aleph0_lt_aleph_one.le.trans_eq hX.symm)
  let w : Stage := ⟨first,omega_pos 1,omega_lt_omega.mpr one_lt_two⟩
  refine maximal_of_generic hX w K _ (fun _ _ U => ?_)
  let s : Example K := sampleOfComplete U
  exact ⟨Tower.History.rigid U le_rfl,s.X.sat,s.rank,(processCode_eq s.rank s.recv).trans s.grade⟩

/-- In particular this holds in the unique class of internal rank ω₁. -/
theorem maximal_internal_class (hX : #X = ℵ₁) (M : Model.{u}) (h : AtInternal first M) :
    #(IsoClasses (InScottClass (X := X) M)) = 2 ^ ℵ₁ :=
  maximal_process_class hX M ((process_iff_internal M).mpr (.inl h))

/-- The full spectrum in size ℵ₁, with no rank restriction. -/
theorem maximal_aleph_one (hX : #X = ℵ₁) :
    #(IsoClasses (ModelsSentence (X := X))) = 2 ^ ℵ₁ := by
  have : Infinite X := infinite_iff.mpr (aleph0_lt_aleph_one.le.trans_eq hX.symm)
  exact maximal_of_generic hX ⟨first,omega_pos 1,omega_lt_omega.mpr one_lt_two⟩ 0 _
    (fun _ _ U => (sampleOfComplete U).X.sat)

/-- Across all ranks, exactly ℵ₂ Scott classes each contain 2^ℵ₁
nonisomorphic rigid models of size ℵ₁. -/
theorem many_maximal_rigid_classes (hX : #X = ℵ₁) :
    #({q : AllProcesses.{u} |
      #(IsoClasses (RigidInClass (X := X) q.out.val)) = 2 ^ ℵ₁}) = ℵ_ 2 := by
  apply count_including_generics
  intro w big s
  let q : AllProcesses.{u} := ⟦⟨s.X,trivial⟩⟧
  have same : PotentialIso (L := chartLanguage) s.X.carrier q.out.val.carrier :=
    Quotient.exact (Quotient.out_eq q).symm
  have eq : RigidInClass (X := X) q.out.val = RigidInClass s.X := by
    funext a
    let := a
    exact propext (and_congr_left' (and_congr_right' ⟨fun h => h.trans same.symm,
      fun h => h.trans same⟩))
  change #(IsoClasses (RigidInClass (X := X) q.out.val)) = 2 ^ ℵ₁
  rw [eq]
  exact maximal_rigid_generic hX w big s.X s.recv s.generic

end VCSimpler.Scott
