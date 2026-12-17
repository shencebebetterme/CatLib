/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:27:27 +08:00
-/
import CatLib.TensorCategory.Reconstruction.Quasi.Coassoc
import CatLib.HopfAlgebra.Quantum.QuasiHopf

/-! Regression tests for EGNO (5.21). -/

open CategoryTheory CatLib CatLib.FiberEnd
open scoped TensorProduct
universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F)
local notation "H" => End F
local notation "Δ" => quasiComul k F J

/-- The actual unit has the precise conjugation convention in the
`QuasiBialgebra.quasi_coassoc` field. -/
example : ∀ h, (Δ).toLinearMap.lTensor H (Δ h) =
    (quasiAssociator k F J).val *
      TensorProduct.assoc k H H H ((Δ).toLinearMap.rTensor H (Δ h)) *
      (quasiAssociator k F J)⁻¹.val :=
  quasi_coassoc k F J

/-- Only the action on pure tensors is needed for any proposed associator. -/
example (Φ : (H ⊗[k] (H ⊗[k] H))ˣ)
    (hΦ : ∀ {X Y Z : C} (x : F.obj X) (y : F.obj Y) (z : F.obj Z),
      TensorProduct.map (endEvaluation F X x)
        (TensorProduct.map (endEvaluation F Y y) (endEvaluation F Z z)) Φ.val =
      (quasiAssociatorIso k F J X Y Z).hom.hom (x ⊗ₜ[k] (y ⊗ₜ[k] z))) (a : H) :
    (Δ).toLinearMap.lTensor H (Δ a) =
      Φ.val * TensorProduct.assoc k H H H ((Δ).toLinearMap.rTensor H (Δ a)) * (Φ⁻¹).val := by
  apply quasi_coassoc_of_app k F J Φ _ a
  intro X Y Z
  apply ModuleCat.MonoidalCategory.tensor_ext₃
  intro x y z
  exact (tripleEndAlgHom_apply k F Φ.val (X := X) (Y := Y) (Z := Z) x y z).symm.trans
    (hΦ (X := X) (Y := Y) (Z := Z) x y z)

#check CatLib.QuasiBialgebra.quasi_coassoc
#print axioms CatLib.FiberEnd.eval_quasi_left_iterate
#print axioms CatLib.FiberEnd.eval_quasi_right_iterate
#print axioms CatLib.FiberEnd.quasi_left_iterate_app
#print axioms CatLib.FiberEnd.quasi_right_iterate_app
#print axioms CatLib.FiberEnd.quasi_iterates_intertwine
#print axioms CatLib.FiberEnd.quasi_coassoc_of_app
#print axioms CatLib.FiberEnd.quasi_coassoc
