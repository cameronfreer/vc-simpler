module

public import VCSimpler.FO.TriangleEffectiveTestsPattern

/-! # Signed T2 tests in the graph language -/

@[expose] public section

namespace VCSimpler.FO.TriangleGraph.EffectiveTests

open FirstOrder FirstOrder.Language HubFormulas TauCeti
open scoped EffectiveSearch.Graph
open Auxiliary.EffectiveAge (conjCode primrec_conjCode closeCode primrec_closeCode)
open Auxiliary.EffectiveTests (slots slots_entries primrec_slots entries lengthsFor
  primrec_lengthsFor mem_lengthsFor)
open Auxiliary.EffectiveDiagram (symbolCode)
open Primrec (const fst snd)
open TestIndices (Atom)

variable {n k m : ℕ} {V : Type}

/-- Which center of the padded test supplies each original argument. -/
def index (a : Atom Auxiliary.lang) (i : Fin a.n) : Fin a.size :=
  Fin.castLE a.arity_le_size (a.slots i)

def Reports (G : SimpleGraph V) (a : Atom Auxiliary.lang) (x : Fin a.n → V) :=
  ∃ c u w, Pattern G c u w ∧ ∀ i, c (index a i) = x i

theorem literal_iff (G : SimpleGraph V) (R : Auxiliary.lang.Relations k) (b : Bool)
    (x : Fin k → V) :
    letI := model G
    (T2.literal R b).Realize x ↔ ∃ p, Reports G ⟨k,R,b,p⟩ x := by
  let := model G
  let : Finite (TestIndices.Pattern k) := by unfold TestIndices.Pattern; infer_instance
  simp only [T2.literal, Formula.realize_iSup, Formula.realize_inf, T2.realize_guard,
    Formula.realize_relabel]
  apply exists_congr
  intro p
  have test_iff := realize_test G (x ∘ p.position) (Atom.mk k R b p).arity_le_size
  apply (and_congr_right fun _ => test_iff).trans
  constructor
  · rintro ⟨hp,c,u,w,h,hc⟩
    refine ⟨c,u,w,h,fun i => (hc (p.slots i)).trans ?_⟩
    change x (p.position (p.slots i)) = x i
    rw [p.position_slots, hp]
    exact (TestIndices.firstIndex_spec x i).1
  · rintro ⟨c,u,w,h,hc⟩
    let a : Atom Auxiliary.lang := ⟨k,R,b,p⟩
    have inj : Function.Injective (c ∘ Fin.castLE a.arity_le_size) :=
      h.1.comp (Fin.castLE_injective _)
    have eq : p.expand (c ∘ Fin.castLE a.arity_le_size) = x := funext hc
    refine ⟨(TestIndices.pattern_expand p inj).symm.trans (congrArg TestIndices.pattern eq), c,u,w,h,fun i => ?_⟩
    have e := hc (p.position i)
    change c (Fin.castLE a.arity_le_size (p.slots (p.position i))) = _ at e
    rw [p.slots_position] at e
    exact e

/-- Equating the arguments with their prescribed centers checks the equality
pattern at the same time, since the centers are pairwise distinct. -/
def bindArgs (n k : ℕ) (s x : List ℕ) : ℕ :=
  conjCode (n + k * 7) x.length fun i =>
    GraphValidity.equalCode (n + k * 7) (atSlot n (s.getD i 0) 0) (x.getD i 0)

theorem prim_bindArgs {α : Type} [Primcodable α] {n k : α → ℕ} {s x : α → List ℕ}
    (hn : Primrec n) (hk : Primrec k) (hs : Primrec s) (hx : Primrec x) :
    Primrec fun a => bindArgs (n a) (k a) (s a) (x a) := by
  have hm := Primrec.nat_add.comp hn (Primrec.nat_mul.comp hk (const 7))
  exact primrec_conjCode hm (Primrec.list_length.comp hx)
    (GraphValidity.prim_equal (hm.comp fst) (prim_slot (hn.comp fst)
      ((Primrec.list_getD 0).comp (hs.comp fst) snd) (const 0))
      ((Primrec.list_getD 0).comp (hx.comp fst) snd)).to₂

theorem codes_bindArgs (s : Fin m → Fin k) (x : Fin m → Fin n) :
    Codes (n + k * 7) (bindArgs n k (List.ofFn (Fin.val ∘ s)) (List.ofFn (Fin.val ∘ x)))
      (fun _ _ v => ∀ i, v (slot n (s i) 0) = v (Fin.castAdd (k*7) (x i))) := by
  rw [bindArgs, List.length_ofFn]
  refine codes_conj _ (fun i => fun _ _ v =>
    v (slot n (s i) 0) = v (Fin.castAdd (k*7) (x i))) ?_
  intro i
  simp only [List.getD_eq_getElem _ _ (show i.val < (List.ofFn (Fin.val ∘ s)).length by simp),
    List.getD_eq_getElem _ _ (show i.val < (List.ofFn (Fin.val ∘ x)).length by simp),
    List.getElem_ofFn, Function.comp_apply]
  exact equal (slot n (s i) 0) (Fin.castAdd (k*7) (x i))

abbrev Guard := ℕ × List (ℕ × ℕ)

def guarded (n : ℕ) (x : List ℕ) (g : Guard) :=
  closeCode (g.1 * 7) (FormulaCode.inf (patternCode n g.1) (bindArgs n g.1 (slots g.2) x))

theorem prim_guarded {α : Type} [Primcodable α] {n : α → ℕ} {x : α → List ℕ} {g : α → Guard}
    (hn : Primrec n) (hx : Primrec x) (hg : Primrec g) :
    Primrec fun a => guarded (n a) (x a) (g a) :=
  primrec_closeCode.comp (Primrec.nat_mul.comp (fst.comp hg) (const 7))
    (FormulaCode.primrec₂_inf.comp (primrec_patternCode.comp hn (fst.comp hg))
      (prim_bindArgs hn (fst.comp hg) (primrec_slots.comp (snd.comp hg)) hx))

theorem codes_guarded (a : Atom Auxiliary.lang) (x : Fin a.n → Fin n) :
    Codes n (guarded n (List.ofFn (Fin.val ∘ x)) (a.size, entries a.pattern))
      (fun _ G v => Reports G a (v ∘ x)) := by
  have eq : slots (entries a.pattern) = List.ofFn (Fin.val ∘ index a) := slots_entries a.pattern
  dsimp only [guarded]
  rw [eq]
  apply (bind ((codes_pattern n a.size).inf (codes_bindArgs (index a) x))).congr
  intro V G v
  simp only [Function.comp_def, slot, Fin.append_right, Fin.append_left]
  constructor
  · rintro ⟨w, h, hx⟩
    exact ⟨_, _, _, h.pattern, hx⟩
  · rintro ⟨c,u,y,h,hc⟩
    obtain ⟨w,hw,eqw⟩ := stage h
    exact ⟨w, hw, fun i => (eqw _).trans (hc i)⟩

/-- Enumeration order is irrelevant. All preimages of the same formula code
have equivalent semantics by injectivity of syntax coding. -/
theorem codes_choices {ι : Type} (l : List ℕ) (f : ι → ℕ) (R : ι → Sem n)
    (cover : ∀ x, x ∈ l ↔ ∃ i, f i = x) (h : ∀ i, Codes n (f i) (R i)) :
    Codes n (disjoin n l) (fun V G v => ∃ i, R i V G v) := by
  let S : ℕ → Sem n := fun x V G v => ∃ i, f i = x ∧ R i V G v
  have each (x) (hx : x ∈ l) : Codes n x (S x) := by
    obtain ⟨i,rfl⟩ := (cover x).mp hx
    obtain ⟨φ,e,k⟩ := h i
    refine ⟨φ,e,?_⟩
    intro V G v
    refine ⟨fun a => ⟨i,rfl,(k V G v).mp a⟩, ?_⟩
    rintro ⟨j,eq,hj⟩
    obtain ⟨ψ,code,r⟩ := h j
    have same := BoundedFormula.code_injective (code.trans (eq.trans e.symm))
    subst ψ
    exact (r V G v).mpr hj
  have a := codes_disjoin l id S each
  rw [List.map_id] at a
  exact a.congr fun _ _ _ =>
    ⟨fun ⟨_,_,i,_,hi⟩ => ⟨i,hi⟩, fun ⟨i,hi⟩ => ⟨_,(cover _).mpr ⟨i,rfl⟩,i,rfl,hi⟩⟩

def literal (n : ℕ) (b : Bool) (d : Auxiliary.EffectiveDiagram.Atom) :=
  disjoin n ((lengthsFor d.1 b).map (guarded n d.2))

theorem prim_literal {α : Type} [Primcodable α] {n : α → ℕ} {b : α → Bool}
    {d : α → Auxiliary.EffectiveDiagram.Atom} (hn : Primrec n) (hb : Primrec b) (hd : Primrec d) :
    Primrec fun a => literal (n a) (b a) (d a) :=
  primrec_disjoin.comp hn (Primrec.list_map (primrec_lengthsFor.comp (fst.comp hd) hb)
    (prim_guarded (hn.comp fst) ((snd.comp hd).comp fst) snd).to₂)

theorem codes_literal (R : Auxiliary.lang.Relations k) (b : Bool) (x : Fin k → Fin n) :
    Codes n (literal n b (symbolCode ⟨k,R⟩, List.ofFn (Fin.val ∘ x)))
      (fun _ G v => letI := model G; (T2.literal R b).Realize (v ∘ x)) := by
  unfold literal
  refine (codes_choices _ (fun p : TestIndices.Pattern k =>
    guarded n (List.ofFn (Fin.val ∘ x)) ((Atom.mk k R b p).size, entries p))
    (fun p => fun _ G v => Reports G ⟨k,R,b,p⟩ (v ∘ x))
    ?_ (fun p => codes_guarded ⟨k,R,b,p⟩ x)).congr ?_
  case refine_2 => intro V G v; exact (literal_iff G R b (v ∘ x)).symm
  intro y
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨m,l⟩,hm,rfl⟩
    obtain ⟨p,hm,hl⟩ := (mem_lengthsFor R b).mp hm
    exact ⟨p,congrArg (guarded n (List.ofFn (Fin.val ∘ x))) (Prod.ext hm hl)⟩
  · rintro ⟨p,rfl⟩
    exact ⟨_, (mem_lengthsFor R b).mpr ⟨p,rfl,rfl⟩, rfl⟩

end VCSimpler.FO.TriangleGraph.EffectiveTests
