module

public import VCSimpler.Interlevel
public import TauCeti.ModelTheory.BackAndForth.Presentation
public import TauCeti.ModelTheory.BackAndForth.Countable

/-! # Counting terminal models by a common class of requests above a seed -/

@[expose] public section

namespace VCSimpler.Reading

open Coding TauCeti FirstOrder

variable {M N : Type*} [chartLanguage.Structure M] [chartLanguage.Structure N] {ξ : Ordinal.{0}}

def RequestClass (ξ : Ordinal.{0}) := ∀ n, Chart (Fin n) ξ → ∀ k, Chart (Fin (n+k)) ξ → Prop

/-- Above a finite seed, each occurring extension belongs to the indicated
class, and every extension in the class with this labeled root occurs. -/
def ExactAbove (l : M → Stamp) (seed : Set M) (P : RequestClass ξ) :=
  ∀ n (A : Chart (Fin n) ξ) (xs : Fin n → M), Occurs l A xs → seed ⊆ Set.range xs →
    ∀ k (D : Chart (Fin (n+k)) ξ), A.base.Fits D.base (Fin.castAdd k) →
    (∀ i, A.label i = D.label (Fin.castAdd k i)) →
    ((∃ ys : Fin k → M, Occurs l D (Fin.append xs ys)) ↔ P n A k D)

private def SeedMatch (l : M → Stamp) (k : N → Stamp) (sm : Set M) (sn : Set N)
    {n} (a : Fin n → M) (b : Fin n → N) :=
  ∃ m, ∃ C : Chart (Fin m) ξ, ∃ xs : Fin m → M, ∃ ys : Fin m → N, ∃ f : Fin n → Fin m,
    Occurs l C xs ∧ Occurs k C ys ∧ sm ⊆ Set.range xs ∧ sn ⊆ Set.range ys ∧
    xs ∘ f = a ∧ ys ∘ f = b

private theorem swap {l : M → Stamp} {k : N → Stamp} {sm sn n a b}
    (h : SeedMatch (ξ := ξ) (n := n) l k sm sn a b) : SeedMatch (ξ := ξ) k l sn sm b a := by
  obtain ⟨m,C,xs,ys,f,src,dst,hm,hn,ha,hb⟩ := h
  exact ⟨m,C,ys,xs,f,dst,src,hn,hm,hb,ha⟩

private theorem larger {m d : ℕ} {Z : Type*} (a : Fin m → Z) (b : Fin d → Z) : Set.range a ⊆ Set.range (Fin.append a b) := by
  rintro _ ⟨i,rfl⟩; exact ⟨Fin.castAdd d i,by simp⟩

private theorem extend_seed {l : M → Stamp} {k : N → Stamp} {sm sn n a b} {P : RequestClass ξ}
    (u : Lawful ξ l) (um : ExactAbove l sm P) (vn : ExactAbove k sn P)
    (h : SeedMatch (ξ := ξ) (n := n) l k sm sn a b) (x : M) :
    ∃ y, SeedMatch (ξ := ξ) l k sm sn (Fin.snoc a x) (Fin.snoc b y) := by
  obtain ⟨m,C,xs,ys,f,src,dst,hm,hn,rfl,rfl⟩ := h
  obtain ⟨d,D,zs,diag,p,hp⟩ := cover_tuple u xs (diagram_of_names u src.1).1 (fun _ : Fin 1 => x)
  let j := p 0
  have hj : Fin.append xs zs j = x := hp 0
  let sides := Fin.append xs zs
  let F := u.namedChart D sides (names_self diag)
  have ok : C.base.Fits D (Fin.castAdd d) := fits_of_names diag C.base _ (by simpa [Function.comp_def] using src.1)
  have labels (i) : C.label i = F.label (Fin.castAdd d i) := by simpa [F,sides,Lawful.namedChart] using (src.2 i).symm
  have req := (um _ _ xs src hm d F ok labels).mp ⟨zs,names_self diag,fun _ => rfl⟩
  obtain ⟨ws,occ⟩ := (vn _ _ ys dst hn d F ok labels).mpr req
  let image := Fin.append ys ws
  let g : Fin (n+1) → Fin (m+d) := Fin.snoc (Fin.castAdd d ∘ f) j
  refine ⟨image j,m+d,F,sides,image,g,⟨names_self diag,fun _ => rfl⟩,occ,hm.trans (larger ..),
    hn.trans (larger ..),?_,?_⟩
  · funext i; induction i using Fin.lastCases <;> simp [sides,g,Function.comp_def,hj]
  · funext i; induction i using Fin.lastCases <;> simp [image,g,Function.comp_def]

theorem compare_exact_above {l : M → Stamp} {k : N → Stamp}
    {sm sn} {P : RequestClass ξ} (u : Lawful ξ l) (v : Lawful ξ k)
    (um : ExactAbove l sm P) (vn : ExactAbove k sn P)
    {n} (C : Chart (Fin n) ξ) (xs : Fin n → M) (ys : Fin n → N)
    (src : Occurs l C xs) (dst : Occurs k C ys) (hm : sm ⊆ Set.range xs) (hn : sn ⊆ Set.range ys) :
    PotentialIso (L := chartLanguage) M N ∧ ∀ α : Ordinal.{0}, BFEquiv (L := chartLanguage) α n xs ys := by
  let S : Set (Σ m, (Fin m → M) × (Fin m → N)) := {t | SeedMatch (ξ := ξ) l k sm sn t.2.1 t.2.2}
  suffices sys : IsTupleBFSystem (L := chartLanguage) S from
    ⟨sys.potentialIso,fun α => sys.bfEquiv α ⟨n,C,xs,ys,id,src,dst,hm,hn,rfl,rfl⟩⟩
  refine ⟨⟨n,C,xs,ys,Fin.elim0,src,dst,hm,hn,Subsingleton.elim ..,Subsingleton.elim ..⟩,?_,?_,?_⟩
  · rintro i a b ⟨m,D,z,w,f,hz,hw,_,_,ha,hb⟩
    change z ∘ f = a at ha
    change w ∘ f = b at hb
    rw [← ha, ← hb]
    exact atomic_of_diagrams (diagram_of_names u hz.1) (diagram_of_names v hw.1) f
  · exact fun h x => extend_seed u um vn h x
  · intro m a b h y
    obtain ⟨x,hx⟩ := extend_seed v vn um (swap h) y
    exact ⟨x,swap hx⟩

theorem potential_of_exact_empty {l : M → Stamp} {k : N → Stamp} {P : RequestClass ξ}
    (u : Lawful ξ l) (v : Lawful ξ k) (hm : ExactAbove l ∅ P) (hn : ExactAbove k ∅ P) :
    PotentialIso (L := chartLanguage) M N := by
  let D := (Chart.allTop Uniform.emptyChart).promote (show 0 ≤ ξ from bot_le)
  exact (compare_exact_above u v hm hn D Fin.elim0 Fin.elim0
    ⟨names_empty u,fun i => Fin.elim0 i⟩ ⟨names_empty v,fun i => Fin.elim0 i⟩
    (Set.empty_subset _) (Set.empty_subset _)).1

theorem iso_of_exact_above [Countable M] [Countable N] {l : M → Stamp} {k : N → Stamp}
    {sm sn} {P : RequestClass ξ} (u : Lawful ξ l) (v : Lawful ξ k)
    (um : ExactAbove l sm P) (vn : ExactAbove k sn P)
    {n} (C : Chart (Fin n) ξ) (xs : Fin n → M) (ys : Fin n → N)
    (src : Occurs l C xs) (dst : Occurs k C ys) (hm : sm ⊆ Set.range xs) (hn : sn ⊆ Set.range ys) :
    Nonempty (M ≃[chartLanguage] N) := by
  exact countable_potentialIso_iff_iso.mp (compare_exact_above u v um vn C xs ys src dst hm hn).1

end VCSimpler.Reading
