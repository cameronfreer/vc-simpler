module

public import VCSimpler.FO.AuxiliaryEffectiveDiagramOrder

/-! # An effective S5 sentence compiler

The input consists of height, parameter count, order positions, root
positions, and the positive atoms on all positions including the last
witness. The output uses an explicit order of conjunctions. Agreement
with the abstract S5 sentence is semantic, independent of the arbitrary
enumerations used by finite infima.
-/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language Encodable Primrec

open TauCeti ExtensionRequest

abbrev Input := ℕ × ℕ × List ℕ × List ℕ × Table

def body (p : Input) : ℕ :=
  let (h,n,o,r,T) := p
  FormulaCode.imp
    (FormulaCode.inf (theta h (n+1) o T) (matrix h (n+1) r T))
    (matrix h (n+1) (List.range (n+1)) T)

def compile (p : Input) : ℕ := FormulaCode.all^[p.2.1] (FormulaCode.ex (body p))

theorem primrec_body : Primrec body := by
  have n : Primrec (fun p : Input => p.2.1 + 1) := succ.comp (fst.comp snd)
  have t : Primrec (fun p : Input => p.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  exact FormulaCode.primrec₂_imp.comp
    (FormulaCode.primrec₂_inf.comp (primrec_theta fst n (fst.comp (snd.comp snd)) t)
      (primrec_matrix fst n (fst.comp (snd.comp (snd.comp snd))) t))
    (primrec_matrix fst n (list_range.comp n) t)

theorem primrec_compile : Primrec compile :=
  nat_iterate (h := fun _ => FormulaCode.all) (fst.comp snd)
    (FormulaCode.primrec_ex.comp primrec_body) (to₂ (FormulaCode.primrec_all.comp snd))

variable {n : ℕ} {I U X : Type}

theorem code_alls (φ : Form n) : φ.alls.code = FormulaCode.all^[n] φ.code := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [BoundedFormula.alls,ih,BoundedFormula.code_all]
    rfl

theorem Codes.imp {c d : ℕ} {P Q : Sem n} (a : Codes n c P) (b : Codes n d Q) :
    Codes n (FormulaCode.imp c d) (fun M _ v => P M v → Q M v) := by
  obtain ⟨φ,h,rfl,k⟩ := a
  obtain ⟨ψ,l,rfl,j⟩ := b
  refine ⟨φ.imp ψ,h.imp l,BoundedFormula.code_imp _ _,?_⟩
  intro M _ v
  rw [BoundedFormula.realize_imp,k,j]

def positions (e : U ⊕ X ≃ Fin n) : ((U ⊕ X) ⊕ Unit) ↪ Fin (n+1) where
  toFun := Sum.elim (fun x => (e x).castSucc) (fun _ => Fin.last n)
  inj' := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (e.injective (Fin.ext (congrArg (Fin.val : Fin (n+1) → ℕ) h)))
    · exact (Fin.castSucc_ne_last (e x) h).elim
    · exact (Fin.castSucc_ne_last (e y) h.symm).elim
    · exact congrArg Sum.inr (Subsingleton.elim _ _)

theorem positions_span (e : U ⊕ X ≃ Fin n) :
    Spans (positions e) (List.range (n+1)) := by
  intro i
  rw [List.mem_range]
  constructor
  · intro hi
    suffices ∀ j : Fin (n+1), ∃ x, positions e x = j by
      obtain ⟨x,hx⟩ := this ⟨i,hi⟩
      exact ⟨x,congrArg Fin.val hx⟩
    intro j
    cases j using Fin.lastCases with
    | last => exact ⟨.inr (),rfl⟩
    | cast j =>
      obtain ⟨x,rfl⟩ := e.surjective j
      exact ⟨.inl x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact (positions e x).isLt

theorem exists_slots {α : Type} [Finite α] (e : α ↪ Fin n) :
    ∃ l, Spans e l := by
  classical
  let _ := Fintype.ofFinite α
  exact ⟨(Finset.univ.image (number e)).toList,fun i => by simp⟩

variable [Finite I] [Finite U] [Finite X] {q : ExtensionRequest I U X}
  {extra : BlockCondition} {o r : List ℕ} {T : Table}

/-- Conditions connecting the numeric slots to a particular finite request. -/
structure Represents (q : ExtensionRequest I U X) (e : U ⊕ X ≃ Fin n)
    (o r : List ℕ) (T : Table) : Prop where
  order : Spans (orders (positions e)) o
  root : Spans (q.rootInclusion.trans (positions e)) r
  valid : T ∈ tables q.height (n+1)
  full : read (number (positions e)) q.height T = q.full

theorem represents (hq : q.Legal extra) (e : U ⊕ X ≃ Fin n) :
    ∃ o r T, Represents q e o r T := by
  obtain ⟨o,ho⟩ := exists_slots (orders (positions e))
  obtain ⟨r,hr⟩ := exists_slots (q.rootInclusion.trans (positions e))
  obtain ⟨T,ht,eq⟩ := exists_table (number (positions e))
    (fun x => (positions e x).isLt) q.full hq.symbols
  exact ⟨o,r,T,ho,hr,ht,eq⟩

variable {e : U ⊕ X ≃ Fin n}

theorem Represents.codes (a : Represents q e o r T) (hq : q.Legal extra) :
    Codes (n+1) (body (q.height,n,o,r,T)) (fun _ _ v =>
      q.Ordered (v ∘ orders (positions e)) ∧
        q.root.Matches (v ∘ (q.rootInclusion.trans (positions e))) →
      q.full.Matches (v ∘ positions e)) := by
  have full := codes_matrix (positions_span e) q.height T
  rw [a.full] at full
  have root := codes_matrix a.root q.height T
  have eq : read (number (q.rootInclusion.trans (positions e))) q.height T = q.root := by
    change (read (number (positions e)) q.height T).restrict q.rootInclusion = q.root
    rw [a.full]
    rfl
  rw [eq] at root
  exact ((codes_theta hq a.order a.valid a.full).inf root).imp full

/-- Compiling a legal request produces a single-witness universal-existential
sentence equivalent to that request, even on the empty structure. -/
theorem Represents.correct (a : Represents q e o r T) (hq : q.Legal extra) :
    ∃ ψ : Form (n+1), ψ.IsQF ∧ ψ.ex.alls.code = compile (q.height,n,o,r,T) ∧
      ∀ (M : Type) [lang.Structure M], M ⊨ ψ.ex.alls ↔ M ⊨ q.sentence := by
  obtain ⟨ψ,hψ,code,sem⟩ := a.codes hq
  refine ⟨ψ,hψ,by rw [code_alls,BoundedFormula.code_ex,code]; rfl,?_⟩
  intro M inst
  have step (v : Fin n → M) (u : U → M) (x : X → M) (eq : v ∘ e = Sum.elim u x) (y : M) :
      ψ.Realize default (Fin.snoc v y) ↔
        (q.Ordered u ∧ q.root.Matches (Sum.elim (u ∘ q.old) x) →
          q.full.Matches (Sum.elim (Sum.elim u x) (fun _ => y))) := by
    have all : (Fin.snoc v y : Fin (n+1) → M) ∘ positions e =
        Sum.elim (Sum.elim u x) (fun _ => y) := by
      rw [← eq]
      funext z
      cases z <;> simp [positions]
    simp only [sem]
    have ord : (Fin.snoc v y : Fin (n+1) → M) ∘ orders (positions e) = u :=
      funext fun i => congrFun all (.inl (.inl i))
    have root : (Fin.snoc v y : Fin (n+1) → M) ∘ (q.rootInclusion.trans (positions e)) =
        Sum.elim (u ∘ q.old) x := by
      funext i
      cases i with
      | inl j => exact congrFun all (.inl (.inl (q.old j)))
      | inr j => exact congrFun all (.inl (.inr j))
    rw [ord,root,all]
  rw [hq.realize_iff]
  simp only [Sentence.Realize,BoundedFormula.realize_alls,BoundedFormula.realize_ex]
  constructor
  · intro h u x ord root
    obtain ⟨y,hy⟩ := h (Sum.elim u x ∘ e.symm)
    exact ⟨y,(step _ u x (by ext; simp) y).mp hy ⟨ord,root⟩⟩
  · intro h v
    let u (i : U) := v (e (.inl i))
    let x (i : X) := v (e (.inr i))
    have eq : v ∘ e = Sum.elim u x := by funext i; cases i <;> rfl
    by_cases ready : q.Ordered u ∧ q.root.Matches (Sum.elim (u ∘ q.old) x)
    · obtain ⟨y,hy⟩ := h u x ready.1 ready.2
      exact ⟨y,(step v u x eq y).mpr fun _ => hy⟩
    · exact ⟨u (q.old (q.named 0)),(step v u x eq _).mpr fun p => (ready p).elim⟩


end VCSimpler.FO.Auxiliary.EffectiveDiagram
