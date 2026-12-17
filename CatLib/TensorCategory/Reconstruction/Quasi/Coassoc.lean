/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:26:44 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.CoassocEvaluation
public import CatLib.TensorCategory.Reconstruction.Quasi.Associator

/-! # Quasi-coassociativity of the reconstructed coproduct (EGNO 5.12.4) -/

@[expose] public section
namespace CatLib.FiberEnd
open CategoryTheory
open scoped TensorProduct

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F)
local notation "Δ" => quasiComul k F J
local notation "Φ" => quasiAssociator k F J
local notation "H" => End F

/-- EGNO (5.21). The right iterate of the coproduct is conjugate to the
left iterate by the associator obtained from diagram (5.20). -/
theorem quasi_coassoc (a : H) :
    (Δ).toLinearMap.lTensor H (Δ a) =
      (Φ).val * TensorProduct.assoc k H H H ((Δ).toLinearMap.rTensor H (Δ a)) * (Φ⁻¹).val :=
  quasi_coassoc_of_app k F J Φ (quasiAssociator_app k F J) a

end CatLib.FiberEnd
