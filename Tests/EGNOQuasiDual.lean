/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:50:52 +08:00
-/
import CatLib.TensorCategory.Reconstruction.Quasi.Dual
import CatLib.TensorCategory.Reconstruction.Quasi.Bialgebra

/-! EGNO §5.13. Only bijectivity below needs the other choice of duals. -/
noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.FiberEnd
universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] (F : C ⥤ ModuleCat.{w} k)

example (ξ : F ≅ quasiDual k F) : End F →ₐ[k] (End F)ᵐᵒᵖ := quasiAntipode k F ξ

variable [Abelian C] [Linear k C] [MonoidalPreadditive C] (J : QuasiFiberStructure k F)

example [MultiringCategory k C] : QuasiFiberStructure k (quasiDual k F) :=
  quasiDualStructure k F J

variable [RingCategory k C] [FiniteAbelianCategory k C]

example : F ≅ quasiDual k F := quasiDualIso k F J

example [LeftRigidCategory C] :
    Function.Bijective (quasiAntipode k F (quasiDualIso k F J)) := by
  let := quasiEnd_finiteDimensional k F J
  exact quasiAntipode_bijective k F (quasiDualIso k F J)

#print axioms CatLib.FiberEnd.quasiDual
#print axioms CatLib.FiberEnd.quasiDualEnd
#print axioms CatLib.FiberEnd.quasiDual_shortExact
#print axioms CatLib.FiberEnd.quasiDualBase
#print axioms CatLib.FiberEnd.quasiDualTensorIso_natural
#print axioms CatLib.FiberEnd.quasiDualStructure
#print axioms CatLib.FiberEnd.quasiDualIso
#print axioms CatLib.FiberEnd.quasiAntipode
#print axioms CatLib.FiberEnd.quasiAntipode_apply
#print axioms CatLib.FiberEnd.quasiDualPairing
#print axioms CatLib.FiberEnd.quasiDual_evaluation_naturality
#print axioms CatLib.FiberEnd.quasiAntipode_evaluation
#print axioms CatLib.FiberEnd.quasiAntipode_injective
#print axioms CatLib.FiberEnd.quasiAntipode_bijective
