module

public import VCSimpler.FO.MarkerInjection
public import VCSimpler.FO.ColourContinuity
public import VCSimpler.FO.Subdivision

/-! # Numbered subdivisions of the freely extended colourings -/

@[expose] public section

namespace VCSimpler.FO.ColourLinks

open Colour ColourModels OrderCoding MarkerInjection

def extra : Hue → ℕ
  | .blank => 2
  | .red => 4
  | .gray => 6

def comparison (J : OrderCode) (i : ℕ) : Hue :=
  if J.val (Nat.unpair i) then .red else .blank

theorem finite_comparison (i : ℕ) : FiniteUse (fun J => comparison J i) := by
  intro J
  obtain ⟨a,b,e⟩ : ∃ a b, Nat.unpair i = (a,b) := ⟨_,_,rfl⟩
  refine ⟨a+b+1,fun K h => ?_⟩
  simp only [comparison,e,h a (by omega) b (by omega)]

/-- Owners occupy even hub indices. The coloured points occupy the odd ones. -/
def length (base : ℕ) (D : Diagram ℕ ℕ) (a b : ℕ) : ℕ :=
  if a % 2 = 0 then
    if b % 2 = 1 ∧ D.owner (b/2) = a/2 then base else 0
  else if b % 2 = 0 then
    if D.owner (a/2) = b/2 then base else 0
  else base + extra (D.colour (a/2) (b/2))

theorem allowed_length {base} (D : Diagram ℕ ℕ) {a b : ℕ}
    (h : 2 ≤ length base D a b) : Subdivision.Links.Allowed base (length base D a b) := by
  unfold length at h ⊢
  unfold Subdivision.Links.Allowed
  split_ifs at h ⊢ <;> try exact ⟨0,by decide,rfl⟩
  all_goals try omega
  cases D.colour (a/2) (b/2)
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨3,by decide,rfl⟩

structure Family (T : OrderCode → Tests ℕ) where
  D : OrderCode → Diagram ℕ ℕ
  valid (J) : Allowed (T J) (D J)
  extension (J) : Extension (T J) (D J)
  marker (J t) : (D J).colour (3*t+2) (3*t+1) = comparison J t
  owners (i) : FiniteUse fun J => (D J).owner i
  colours (i j) : FiniteUse fun J => (D J).colour i j

namespace Family

variable {T : OrderCode → Tests ℕ} (A : Family T) (base : ℕ)

def links : Links where
  length J := length base (A.D J)
  finite a b J := by
    obtain ⟨n, hn⟩ := A.owners (a/2) J
    obtain ⟨m, hm⟩ := A.owners (b/2) J
    obtain ⟨k, hk⟩ := A.colours (a/2) (b/2) J
    refine ⟨n+m+k,fun K h => ?_⟩
    simp only [length, hn K (h.mono (by omega)), hm K (h.mono (by omega)),
      hk K (h.mono (by omega))]

theorem rich (hb : 2 ≤ base) : Rich (A.links base) := by
  intro J a N
  by_cases ha : a % 2 = 0
  · obtain ⟨f,inj,own,_⟩ := owner_sequence (A.extension J) (a/2)
    obtain ⟨_,⟨i,rfl⟩,gt⟩ := (Set.infinite_range_of_injective inj).exists_gt (a+N)
    refine ⟨2*f i+1,by omega,by omega,?_⟩
    simp only [links, length, ha, show (2*f i+1)%2 = 1 by omega,
      show (2*f i+1)/2 = f i by omega, own]
    simpa using hb
  · let b := 2*(a+N)+1
    refine ⟨b,by unfold b; omega,by unfold b; omega,?_⟩
    have odd : b%2 ≠ 0 := by unfold b; omega
    simpa [links, length, ha, odd] using
      hb.trans (Nat.le_add_right base (extra ((A.D J).colour (a/2) (b/2))))

def ports (p : ℕ × ℕ) : ℕ × ℕ :=
  let i := Nat.pair p.1 p.2
  (2*(3*i+1)+1, 2*(3*i+2)+1)

theorem marked : Marked (A.links base) base ports := by
  intro J p
  let i := Nat.pair p.1 p.2
  have e : Nat.unpair i = p := Nat.unpair_pair ..
  change 2*(3*i+1)+1 < 2*(3*i+2)+1 ∧
    length base (A.D J) (2*(3*i+1)+1) (2*(3*i+2)+1) = _
  refine ⟨by omega,?_⟩
  simp only [length, show (2*(3*i+1)+1)%2 ≠ 0 by omega,
    show (2*(3*i+2)+1)%2 ≠ 0 by omega, show (2*(3*i+1)+1)/2 = 3*i+1 by omega,
    show (2*(3*i+2)+1)/2 = 3*i+2 by omega, ite_false,
    (A.D J).symm (3*i+1), A.marker, comparison, e]
  split <;> rfl

theorem embedding (hb : 2 ≤ base) : Embeds (A.links base).graph :=
  embeds_of_markers _ (A.rich base hb) (A.marked base)

end Family

/-- Any family of tests determined locally by finitely many comparisons
admits a continuous family of freely extended colourings. Their numbered
subdivisions form a compact copy of the entire order space. -/
theorem exists_embedding (T : OrderCode → Tests ℕ)
    (ht : ∀ k v, FiniteUse fun J => T J k v) (base : ℕ) (hb : 8 ≤ base) :
    ∃ A : Family T, Embeds (A.links base).graph ∧
      ∀ J, decode base Family.ports ((A.links base).graph J) = J.val := by
  obtain ⟨D,good,owners,colours⟩ := exists_continuous T 0 comparison ht finite_comparison
  let A : Family T :=
    ⟨D, fun J => (good J).1, fun J => (good J).2.1, fun J => (good J).2.2, owners, colours⟩
  have large : 2 ≤ base := by omega
  exact ⟨A, A.embedding base large, decode_graph _ (A.rich base large) (A.marked base)⟩

end VCSimpler.FO.ColourLinks
