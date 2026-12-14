module

public import VCSimpler.FO.AuxiliaryPasteFinite
public import VCSimpler.FO.AuxiliaryPasteMaps
public import VCSimpler.FO.AuxiliaryNodeGlue
public import VCSimpler.FO.AuxiliaryRequestPaste
public import VCSimpler.FO.AuxiliaryExistence
public import VCSimpler.FO.AuxiliaryElementary

/-! # Consistency and completeness of both first-order theories -/

@[expose] public section

namespace VCSimpler.FO.Auxiliary

open FirstOrder FirstOrder.Language

namespace Construction

theorem pasteExists : PasteExists := by
  intro A B M _ _ _ _ _ h k f g top span
  obtain ⟨s,bound,nodes⟩ := span.nodeCompletion
  let str := Paste.model f g top s
  let := str
  have P : Paste.Read h k f g top s :=
    ⟨Paste.pasted span,fun _ _ => Iff.rfl,bound⟩
  exact ⟨str,P.good (nodes P.nodeData) P.maps P.transfers,P.toPasted⟩

theorem amalgamation : Amalgamation := amalgamation_of_paste pasteExists

end Construction

theorem auxiliary_satisfiable : theory.IsSatisfiable :=
  theory_isSatisfiable Construction.amalgamation

theorem graph_satisfiable : graphTheory.IsSatisfiable :=
  graphTheory_isSatisfiable Construction.amalgamation

theorem theory_isComplete : theory.IsComplete := auxiliary_complete auxiliary_satisfiable

theorem graphTheory_isComplete : graphTheory.IsComplete := graph_complete auxiliary_satisfiable

end VCSimpler.FO.Auxiliary
