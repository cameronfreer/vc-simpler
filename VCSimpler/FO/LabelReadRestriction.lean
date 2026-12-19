module

public import VCSimpler.FO.LabelReadMatch

/-! # Restricting a generated match and taking limits at fixed height -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.LabelRead

open FirstOrder FirstOrder.Language Restriction FiniteClosure

variable {M N α β : Type} [lang.Structure M] [lang.Structure N]
  {a : α → M} {b : α → N} {u : β → M} {v : β → N}
  {p : ℕ → M} {q : ℕ → N} {i j : ℕ}

theorem generated_mono (A : Laws M) (hp : MarkedPath p) (le : j ≤ i)
    (sub : Set.range u ⊆ Set.range a) :
    generated p j u ⊆ generated p i a := by
  apply carrier_least ((generated_closed A p i a).truncate (Nat.succ_le_succ le))
  rintro x (rfl|⟨hx,named⟩)
  · exact path_mem A hp a le
  · obtain ⟨k,rfl⟩ := sub hx
    exact coord_mem p i a k named

namespace Match

/-- Only finitely many possibilities at the chosen height, even over
uncountable ambient models. -/
theorem finite [Finite α] (A : Laws M) (B : Laws N)
    (p : ℕ → M) (q : ℕ → N) (i : ℕ) (a : α → M) (b : α → N) :
    Finite (Match p q i a b) := by
  let _ := (generated_finite A p i a).to_subtype
  let _ := (generated_finite B q i b).to_subtype
  apply Finite.of_injective (fun m : Match p q i a b => m.equiv)
  rintro ⟨e,_,_,_,_,_⟩ ⟨f,_,_,_,_,_⟩ (h : e = f)
  cases h
  rfl

variable (m : Match p q i a b)

/-- Reverse a pointed match with the actual inverse on vertices. -/
def symm : Match q p i b a where
  equiv := m.equiv.symm
  matched := by
    have r : (diagram (i+1) m.map).Matches (Subtype.val : generated p i a → M) := by
      rw [← eq_diagram rfl m.diagram_match]
      exact diagram_matches _ _ Subtype.val_injective
    have e : m.map ∘ m.equiv.symm.toEmbedding = Subtype.val := by
      funext x
      exact congrArg Subtype.val (m.equiv.apply_symm_apply x)
    have t := r.restrict m.equiv.symm.toEmbedding
    rw [restrict_eq,e] at t
    exact t
  last := congrArg Subtype.val (m.equiv.symm_apply_eq.mpr (Subtype.ext m.last.symm) :
    m.equiv.symm ⟨q i,last_mem _ _ _⟩ = ⟨p i,last_mem _ _ _⟩)
  coord x hx := by
    have ha := mt (m.unused x).mp hx
    exact congrArg Subtype.val (m.equiv.symm_apply_eq.mpr (Subtype.ext (m.coord x ha).symm) :
      m.equiv.symm ⟨b x,coord_mem q i b x hx⟩ = ⟨a x,coord_mem p i a x ha⟩)
  unused x := (m.unused x).symm
  pair x y := (m.pair x y).symm

theorem lower (le : j ≤ i) :
    (diagram (j+1) (Subtype.val : generated p i a → M)).Matches m.map := by
  refine ⟨m.matched.1,?_⟩
  rintro ⟨s,hs⟩ t
  obtain ⟨lt,um⟩ := (mem_unmarkedSymbols _ _).mp hs
  exact m.matched.2 ⟨s,(mem_unmarkedSymbols _ _).mpr
    ⟨lt.trans (Nat.succ_le_succ le),um⟩⟩ t

/-- Restrict on both coordinates and height. The map on the lower
diagram is the old map itself, including each individual output vertex. -/
theorem restrict (A : Laws M) (B : Laws N) (hp : MarkedPath p) (hq : MarkedPath q)
    (le : j ≤ i) (f : β → α) (ha : ∀ x, a (f x) = u x) (hb : ∀ x, b (f x) = v x) :
    ∃ r : Match p q j u v, ∀ (x : generated p j u) (y : generated p i a),
      x.val = y.val → r.map x = m.map y := by
  have sub : Set.range u ⊆ Set.range a := Set.range_subset_iff.mpr fun x => ⟨f x,ha x⟩
  let inc : generated p j u ↪ generated p i a :=
    Set.embeddingOfSubset _ _ (generated_mono A hp le sub)
  let w := m.map ∘ inc
  have mw : (diagram (j+1) (Subtype.val : generated p j u → M)).Matches w :=
    (m.lower le).restrict inc
  have last : w ⟨p j,last_mem _ _ _⟩ = q j := m.path A B hp hq le
  have coord (x) (hx : u x ∉ Exceptional.unused M) :
      w ⟨u x,coord_mem p j u x hx⟩ = v x := by
    have named : a (f x) ∉ Exceptional.unused M := by rwa [ha]
    have e : inc ⟨u x,coord_mem p j u x hx⟩ =
        ⟨a (f x),coord_mem p i a (f x) named⟩ := Subtype.ext (ha x).symm
    exact (congrArg m.map e).trans ((m.coord _ named).trans (hb x))
  have unused (x) : u x ∈ Exceptional.unused M ↔ v x ∈ Exceptional.unused N := by
    rw [← ha,← hb]; exact m.unused _
  have pair (x y) : u x = u y ↔ v x = v y := by
    rw [← ha,← ha,← hb,← hb]; exact m.pair _ _
  exact ⟨ofMap A B w mw last coord unused pair,fun x y h =>
    congrArg m.map (show inc x = y from Subtype.ext h)⟩

/-- A convenient form for the successor step after a one-node move. -/
theorem restrict_snoc {n : ℕ} {s : Fin n → M} {t : Fin n → N} {x : M} {y : N}
    (r : Match p q i (Fin.snoc s x) (Fin.snoc t y))
    (A : Laws M) (B : Laws N) (hp : MarkedPath p) (hq : MarkedPath q) (le : j ≤ i) :
    ∃ d : Match p q j s t, ∀ (z : generated p j s) (w : generated p i (Fin.snoc s x)),
      z.val = w.val → d.map z = r.map w :=
  r.restrict A B hp hq le Fin.castSucc (fun _ => Fin.snoc_castSucc ..)
    (fun _ => Fin.snoc_castSucc ..)

/-- A decreasing family of requirements indexed by any nonempty linear
order can be met simultaneously at this fixed height. -/
theorem simultaneous [Finite α] (A : Laws M) (B : Laws N) {J : Type} [LinearOrder J]
    [Nonempty J] (P : J → Match p q i a b → Prop)
    (mono : ∀ j k, j ≤ k → ∀ r, P k r → P j r)
    (each : ∀ j, ∃ r, P j r) :
    ∃ r, ∀ j, P j r := by
  classical
  let _ := (finite A B p q i a b)
  let _ := Fintype.ofFinite (Match p q i a b)
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨r₀,_⟩ := each j₀
  by_contra! no
  choose bad fails using no
  let all := Finset.univ.image bad
  have pos : all.Nonempty := ⟨_,Finset.mem_image_of_mem bad (Finset.mem_univ r₀)⟩
  obtain ⟨r,hr⟩ := each (all.max' pos)
  exact fails r (mono _ _ (Finset.le_max' all _ (Finset.mem_image_of_mem bad
    (Finset.mem_univ r))) r hr)

end Match

end VCSimpler.FO.Auxiliary.LabelRead
