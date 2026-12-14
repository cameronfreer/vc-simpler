module

public import VCSimpler.FO.AuxiliaryEffectiveDiagramSyntax

/-! # Compiling full and induced S5 diagrams to formula codes -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary.EffectiveDiagram

open FirstOrder FirstOrder.Language Encodable Primrec

open TauCeti FirstOrder.Language.Structure

def within (a : Atom) (l : List ℕ) : Bool :=
  a.2.all fun i => l.any fun j => decide (j = i)

theorem primrec_within : Primrec₂ within :=
  to₂ (list_all (snd.comp fst) (to₂ (list_any (snd.comp fst)
    (to₂ (Primrec.eq.decide.comp snd (snd.comp fst))))))

theorem within_iff (a : Atom) (l : List ℕ) :
    within a l = true ↔ ∀ i ∈ a.2, i ∈ l := by simp [within]

def cells (h n : ℕ) (l : List ℕ) : Table := (atoms h n).filter fun a => within a l

def equalities (n : ℕ) (l : List ℕ) : List ℕ :=
  l.flatMap fun i => l.map fun j =>
    signed (decide (i = j)) (GraphValidity.equalCode n i j)

def literal (n : ℕ) (T : Table) (a : Atom) : ℕ := signed (holds T a) (relCode n a)

def matrix (h n : ℕ) (l : List ℕ) (T : Table) : ℕ :=
  FormulaCode.inf (conjoin n (equalities n l)) (conjoin n ((cells h n l).map (literal n T)))

variable {β : Type} [Primcodable β] {h n : β → ℕ} {l : β → List ℕ} {T : β → Table}

theorem primrec_cells (hh : Primrec h) (hn : Primrec n) (hl : Primrec l) :
    Primrec fun x => cells (h x) (n x) (l x) := by
  have r : PrimrecRel (fun a b => within a b = true) :=
    Primrec.eq.comp primrec_within (const true)
  exact (r.listFilter.comp (primrec_atoms.comp hh hn) hl).of_eq fun x => by simp [cells]

theorem primrec_equalities : Primrec₂ equalities :=
  to₂ (list_flatMap snd (to₂ (list_map (snd.comp fst)
    (to₂ (primrec_signed.comp (Primrec.eq.decide.comp (snd.comp fst) snd)
      (GraphValidity.prim_equal (fst.comp (fst.comp fst)) (snd.comp fst) snd))))))

theorem primrec_matrix (hh : Primrec h) (hn : Primrec n) (hl : Primrec l) (ht : Primrec T) :
    Primrec fun x => matrix (h x) (n x) (l x) (T x) :=
  FormulaCode.primrec₂_inf.comp (primrec_conjoin.comp hn (primrec_equalities.comp hn hl))
    (primrec_conjoin.comp hn (list_map (primrec_cells hh hn hl)
      (to₂ (primrec_signed.comp (primrec_holds.comp (ht.comp fst) snd)
        (primrec_relCode.comp (hn.comp fst) snd)))))

section Meaning
variable {α : Type} {m H : ℕ} {slots : List ℕ} {tab : Table}

def number (e : α ↪ Fin m) : α ↪ ℕ := e.trans ⟨Fin.val,Fin.val_injective⟩

def Spans (e : α ↪ Fin m) (l : List ℕ) : Prop := ∀ i, i ∈ l ↔ ∃ x, number e x = i

theorem codes_equalities {e : α ↪ Fin m} (sp : Spans e slots) :
    Codes m (conjoin m (equalities m slots)) (fun _ _ v => Function.Injective (v ∘ e)) := by
  let f := fun p : α × α =>
    signed (decide ((e p.1).val = (e p.2).val)) (GraphValidity.equalCode m (e p.1) (e p.2))
  let R : α × α → Sem m := fun p _ _ v => v (e p.1) = v (e p.2) ↔ p.1 = p.2
  have cover (x) : x ∈ equalities m slots ↔ ∃ p, f p = x := by
    have mem := (show ∀ i, i ∈ slots ↔ ∃ x, number e x = i from sp)
    simp only [equalities,List.mem_flatMap,List.mem_map,mem]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
      exact ⟨(i,j),rfl⟩
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  have each (p : α × α) : Codes m (f p) (R p) := by
    apply ((codes_equal (e p.1) (e p.2)).signed _).congr
    intro M _ v
    simp [R,Fin.val_inj,e.injective.eq_iff]
  apply (codes_family _ _ R cover each).congr
  intro M _ v
  exact ⟨fun h i j eq => (h (i,j)).mp eq,fun h p => h.eq_iff⟩

theorem mem_cells {e : α ↪ Fin m} (sp : Spans e slots) (a : Atom) :
    a ∈ cells H m slots ↔ ∃ s : ↥(unmarkedSymbols H), ∃ t : Fin s.val.1 → α,
      key (number e) s.val t = a := by
  rw [cells,List.mem_filter,within_iff]
  constructor
  · rcases a with ⟨b,xs⟩
    rintro ⟨ha,hx⟩
    obtain ⟨hb,len,_⟩ := mem_atoms.mp ha
    obtain ⟨s,hs,rfl⟩ := (mem_symbols H b).mp hb
    change xs.length = s.1 at len
    have ex (i : Fin xs.length) : ∃ x, number e x = xs.get i :=
      (sp _).mp (hx _ (List.get_mem _ i))
    choose t ht using ex
    refine ⟨⟨s,hs⟩,t ∘ Fin.cast len.symm,?_⟩
    refine Prod.ext rfl ?_
    change List.ofFn (number e ∘ t ∘ Fin.cast len.symm) = xs
    rw [← Function.comp_assoc,show number e ∘ t = xs.get from funext ht]
    exact (List.ofFn_congr len xs.get).symm.trans (List.ofFn_get xs)
  · rintro ⟨s,t,rfl⟩
    refine ⟨key_mem _ (fun i => (e i).isLt) _ s.property t,?_⟩
    intro j hj
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' (number e ∘ t) j).mp hj
    exact (sp _).mpr ⟨t i,rfl⟩

theorem codes_matrix {e : α ↪ Fin m} (sp : Spans e slots) (H : ℕ) (tab : Table) :
    Codes m (matrix H m slots tab)
      (fun _ _ v => (read (number e) H tab).Matches (v ∘ e)) := by
  let I := Σ s : ↥(unmarkedSymbols H), Fin s.val.1 → α
  let K := fun i : I => key (number e) i.1.val i.2
  let R : I → Sem m := fun i _ _ v =>
    RelMap i.1.val.2 (v ∘ e ∘ i.2) ↔ holds tab (K i) = true
  have cover (x) : x ∈ (cells H m slots).map (literal m tab) ↔
      ∃ i : I, literal m tab (K i) = x := by
    rw [List.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨s,t,rfl⟩ := (mem_cells sp a).mp ha
      exact ⟨⟨s,t⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,(mem_cells sp _).mpr ⟨i.1,i.2,rfl⟩,rfl⟩
  have each (i : I) : Codes m (literal m tab (K i)) (R i) :=
    (codes_rel i.1.val.2 (e ∘ i.2)).signed _
  apply ((codes_equalities sp).inf (codes_family _ _ R cover each)).congr
  intro M _ v
  exact ⟨fun h => ⟨h.1,fun s t => h.2 ⟨s,t⟩⟩,fun h => ⟨h.1,fun i => h.2 i.1 i.2⟩⟩

end Meaning


end VCSimpler.FO.Auxiliary.EffectiveDiagram
