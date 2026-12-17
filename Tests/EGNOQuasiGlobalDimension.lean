/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:56:38 +08:00
-/
import CatLib.HopfAlgebra.QuasiRep.GlobalDimension

/-! EGNO Example 6.1.9. Both formulas hold in positive characteristic, including nonsemisimple cases. -/

open CategoryTheory CatLib

universe u v
variable {k : Type u} [Field k] [IsAlgClosed k]

example {C : Type*} [Category* C] [FiniteTensorCategory k C] {F : C ⥤ ModuleCat.{u} k}
    (J : QuasiFiberStructure k F) :
    FiniteTensorCategory.globalFPDim k C = (Module.finrank k (End F) : ℝ) :=
  J.globalFPDim_eq_finrank_end

example {H : Type v} [Ring H] [Algebra k H] [FiniteDimensional k H]
    {Q : QuasiBialgebra k H} (h : Q.IsQuasiHopf) :
    letI := h.choose.finiteTensorCategory h.choose_spec
    FiniteTensorCategory.globalFPDim k (FiniteModuleRep k H) = (Module.finrank k H : ℝ) :=
  h.choose.globalFPDim_eq_finrank h.choose_spec

#print axioms CatLib.QuasiTensorStructure.projective_dimension
#print axioms CatLib.QuasiFiberStructure.globalFPDim_eq_finrank_end
#print axioms CatLib.QuasiAntipode.finiteTensorCategory
#print axioms CatLib.QuasiAntipode.globalFPDim_eq_finrank
