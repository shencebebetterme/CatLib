/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:48:05 +08:00
-/
import CatLib.TensorCategory.Reconstruction.Quasi.PairingIdentities
import CatLib.TensorCategory.Reconstruction.Quasi.DualPairing

open CategoryTheory MonoidalCategory CatLib CatLib.FiberEnd CatLib.QuasiBialgebra

#check quasiEvaluation_naturality
#check quasiCoevaluation_naturality
#check coevaluation_of_evaluation
#check quasiAlpha_evaluation
#check quasiBeta_coevaluation
#check quasiS_coevaluation
#check quasi_eval_identity
#check quasi_coeval_identity

#print axioms quasiEvaluation_naturality
#print axioms quasiCoevaluation_naturality
#print axioms coevaluation_of_evaluation
#print axioms quasiAlpha_evaluation
#print axioms quasiBeta_coevaluation
#print axioms quasiS_coevaluation
#print axioms quasi_eval_identity
#print axioms quasi_coeval_identity

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] [RightRigidCategory C] [FiniteAbelianCategory k C]
    (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F)
    (ξ : F ≅ quasiDual k F) (a : End F)

example :
    letI := J.base.finite
    let α := quasiAlpha k F J (quasiDualPairing k F ξ) (quasiDual_evaluation_naturality k F ξ)
    contract (unopAntipode (quasiAntipode k F ξ)) (LinearMap.mulLeft k α) (quasiComul k F J a) =
      quasiCounit k F J a • α := by
  let := J.base.finite
  exact quasi_eval_identity k F J _ (quasiDual_evaluation_naturality k F ξ) _
    (quasiAntipode_evaluation k F ξ) a

example :
    letI := J.base.finite
    let β := quasiBeta k F J (quasiDualPairing k F ξ) (quasiDual_evaluation_naturality k F ξ)
    contract (LinearMap.mulRight k β) (unopAntipode (quasiAntipode k F ξ)) (quasiComul k F J a) =
      quasiCounit k F J a • β := by
  let := J.base.finite
  exact quasi_coeval_identity k F J _ (quasiDual_evaluation_naturality k F ξ) _
    (quasiAntipode_evaluation k F ξ) a
