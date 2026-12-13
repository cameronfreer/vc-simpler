module

public import VCSimpler.Three
public import VCSimpler.SingleTest
public import VCSimpler.TerminalTag

/-! # Classifying all process classes by stage and a countable tag -/

@[expose] public section

namespace VCSimpler.Reading

open TauCeti Ordinal Set Cardinal

universe u
variable {M N : Type u} [chartLanguage.Structure M] [chartLanguage.Structure N]
  {ξ : Ordinal.{0}} {l : M → Stamp} {k : N → Stamp}

/-- A *single point* tests every finite rooted request, even at a successor stage. -/
theorem lists_equal {n} {xs : Fin n → M} {ys : Fin n → N}
    (r : Receiver ξ l) (s : Receiver ξ k)
    (bf : BFEquiv (L := chartLanguage) (ξ + 1) n xs ys)
    {m} {A : Chart (Fin n) ξ} (o : Occurs l A xs) {D : Chart (Fin (n+m)) ξ}
    (hd : A.Embeds D (Fin.castAddEmb m)) :
    (∃ a, Occurs l D (Fin.append xs a)) ↔ ∃ b, Occurs k D (Fin.append ys b) := by
  have other := (depth_iff r s o).mp (bf.mono le_self_add)
  by_cases h : D.Fixed (Fin.castAddEmb m)
  · exact iff_of_true (r.one.finite r.1 hd (fun _ => h) le_top o)
      (s.one.finite s.1 hd (fun _ => h) le_top other)
  obtain ⟨P,_,_,test⟩ := single_test hd h
  rw [test M l xs r o,test N k ys s other]
  have go {U V : Type u} [chartLanguage.Structure U] [chartLanguage.Structure V]
      {p : U → Stamp} {q : V → Stamp} {v : Fin n → U} {w : Fin n → V}
      (i : Receiver ξ p) (j : Receiver ξ q)
      (h : BFEquiv (L := chartLanguage) (ξ + 1) n v w)
      (a : Fin 1 → U) (z : Occurs p P (Fin.append v a)) : ∃ b, Occurs q P (Fin.append w b) := by
    obtain ⟨b,hb⟩ := BFEquiv.exists_bfEquiv_append (β := ξ) 1 (by simpa only [Nat.cast_one] using h) a
    exact ⟨b,(depth_iff i j z).mp hb⟩
  exact ⟨fun ⟨a,z⟩ => go r s bf a z,fun ⟨b,z⟩ => go s r bf.symm b z⟩

open Chart Context in
theorem transfer_one {n} {xs : Fin n → M} {ys : Fin n → N} {A : Chart (Fin n) ξ}
    (r : Receiver ξ l) (s : Receiver ξ k) (o : Occurs l A xs)
    (bf : BFEquiv (L := chartLanguage) (ξ + 1) n xs ys) (h : Determines l (range xs) ξ) :
    Determines k (range ys) ξ := by
  intro m D zs od sub
  let R : Context ξ k := ⟨_,A,ys,(depth_iff r s o).mp (bf.mono le_self_add)⟩
  let C : Context ξ k := ⟨_,D,zs,od⟩
  have rc : R ≤ C := sub
  let f : Fin n ↪ Fin m := ⟨inclusion rc,(chart_fits s.1 rc).1⟩
  obtain ⟨p,e,eq⟩ := enumerate_node f
  have size : n+p = m := by simpa using Fintype.card_congr e
  subst m
  let E := D.reindex e
  have he : E.Embeds D e.toEmbedding := D.reindex_embeds e
  have emb : A.Embeds E (Fin.castAddEmb p) := by
    have a : A.Embeds D f := chart_embeds s.1 rc
    have t := a.comp (Embeds.inverse e he)
    rwa [show f.trans e.symm.toEmbedding = Fin.castAddEmb p from
      Function.Embedding.ext fun i => e.symm_apply_eq.mpr (eq i).symm] at t
  have tuple : Fin.append ys (zs ∘ e ∘ Fin.natAdd n) = zs ∘ e := by
    funext i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left,Function.comp_apply,eq]; exact (point_inclusion rc i).symm
    | right i => rw [Fin.append_right]; rfl
  have copy := (lists_equal r s bf o emb).mpr ⟨_,tuple ▸ od.pull s.1 he⟩
  have fixed := (r.tests emb o copy).2.2 h
  have d := he.fixed_comp.mpr ⟨D.fixed_onto e.toEmbedding,fixed⟩
  rw [show (Fin.castAddEmb p).trans e.toEmbedding = f from Function.Embedding.ext eq] at d
  erw [indices_inclusion s.1 rc]
  simpa only [Fixed,carrier,Finset.map_eq_image] using! d

theorem HasKey.transfer {a : Key ξ} (h : HasKey l a) (r : Receiver ξ l) (s : Receiver ξ k)
    (f : LevelLE (ξ + 1) M N) (g : LevelLE (ξ + 1) N M) : HasKey k a := by
  cases a with
  | inl p =>
    obtain ⟨xs,o,det⟩ := h
    obtain ⟨ys,bf⟩ := f _ xs
    exact ⟨ys,(depth_iff r s o).mp (bf.mono le_self_add),transfer_one r s o bf det⟩
  | inr K =>
    intro n A ys o _ m D fit lab
    obtain ⟨xs,bf⟩ := g n ys
    exact (lists_equal s r bf o (fit.embeds_of_labels lab)).trans (h n A xs ((depth_iff s r o).mp (bf.mono le_self_add))
      (empty_subset _) m D fit lab)

/-- The same test works at countable and uncountable stages. -/
theorem potential_iff_lists (r : Receiver ξ l) (s : Receiver ξ k)
    (stop : ¬ Reaches M (Order.succ ξ) ∨ ¬ Reaches N (Order.succ ξ)) :
    PotentialIso (L := chartLanguage) M N ↔ LevelLE (ξ + 1) M N ∧ LevelLE (ξ + 1) N M := by
  refine ⟨fun p => ⟨.of_potential p _,.of_potential p.symm _⟩,fun ⟨f,g⟩ => ?_⟩
  rcases stop with h|h
  · obtain ⟨a,key⟩ := terminal_key r h
    exact potential_of_tag r s key (key.transfer r s f g) rfl
  · obtain ⟨a,key⟩ := terminal_key s h
    exact potential_of_tag r s (key.transfer s r g f) key rfl

def Describes (M : Type u) [chartLanguage.Structure M] (ξ : Ordinal.{0}) (t : Tag) :=
  ∃ l : M → Stamp, Receiver ξ l ∧ ∃ a : Key ξ, HasKey l a ∧ tag a = t

theorem description (base : Reaches M 0) :
    ∃ ξ < ω_ 2, ¬ Reaches M (Order.succ ξ) ∧ ∃ t, Describes M ξ t := by
  obtain ⟨ξ,lt,⟨l,r⟩,stop⟩ := base.last_any
  obtain ⟨a,h⟩ := terminal_key r stop
  exact ⟨ξ,lt,stop,tag a,l,r,a,h,rfl⟩

theorem potential_iff_description (base : Reaches M 0) (base' : Reaches N 0) :
    PotentialIso (L := chartLanguage) M N ↔
      ∃ ξ < ω_ 2, ∃ t, Describes M ξ t ∧ Describes N ξ t := by
  constructor
  · intro p
    obtain ⟨α,lt,⟨l,r⟩,stop⟩ := base.last_any
    obtain ⟨β,lt',⟨k,s⟩,stop'⟩ := base'.last_any
    rcases le_total α β with le|le
    · obtain ⟨a,h⟩ := terminal_key r stop
      have v := receiver_project s le
      exact ⟨α,lt,tag a,⟨l,r,a,h,rfl⟩,_,v,a,
        h.transfer r v (.of_potential p _) (.of_potential p.symm _),rfl⟩
    · obtain ⟨a,h⟩ := terminal_key s stop'
      have u := receiver_project r le
      exact ⟨β,lt',tag a,⟨_,u,a,h.transfer s u (.of_potential p.symm _) (.of_potential p _),rfl⟩,
        k,s,a,h,rfl⟩
  · rintro ⟨_,_,_,⟨_,u,_,ha,rfl⟩,_,v,_,hb,e⟩
    exact potential_of_tag u v ha hb e.symm

end VCSimpler.Reading

namespace VCSimpler.Scott

open Cardinal Ordinal Reading

universe u

abbrev AllProcesses := Classes (fun _ : Model.{u} => True)

/-- No countability hypothesis on the underlying models. -/
theorem all_processes_le : #AllProcesses.{u} ≤ ℵ_ 2 := by
  have spec (q : AllProcesses.{u}) :
      ∃ p : Set.Iio (ω_ (2 : Ordinal.{0})) × Tag, Describes q.out.val.carrier p.1 p.2 := by
    obtain ⟨ξ,h,_,t,d⟩ := description q.out.val.base
    exact ⟨(⟨ξ,h⟩,t),d⟩
  choose code witness using spec
  have inj : Function.Injective code := by
    intro p q eq
    have k := witness p
    rw [eq] at k
    have h := (potential_iff_description p.out.val.base q.out.val.base).mpr
      ⟨_,(code q).1.property,_,k,witness q⟩
    rw [← Quotient.out_eq p,← Quotient.out_eq q]
    exact Quotient.sound h
  have small : #Tag ≤ ℵ₀ := mk_le_aleph0_iff.mpr inferInstance
  have h := Cardinal.lift_mk_le_lift_mk_of_injective inj
  rw [mk_prod,cardinalMk_Iio,card_omega] at h
  apply Cardinal.lift_le.{1,_}.mp
  apply h.trans
  simp only [Cardinal.lift_mul,Cardinal.lift_aleph,Ordinal.lift_ofNat]
  apply mul_le_of_le (aleph0_le_aleph _) le_rfl
  exact (Cardinal.lift_le_aleph0.mpr (Cardinal.lift_le_aleph0.mpr small)).trans (aleph0_le_aleph _)

end VCSimpler.Scott
