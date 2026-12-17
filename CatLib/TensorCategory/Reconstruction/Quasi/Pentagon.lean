/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:32:10 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.Associator
public import CatLib.TensorCategory.Reconstruction.Quasi.PentagonCoproducts
public import CatLib.TensorCategory.Reconstruction.Quasi.PentagonDiagram
public import CatLib.TensorCategory.Reconstruction.Quasi.PentagonUnit

/-! # The reconstructed pentagon as a four-tensor identity (EGNO 5.22) -/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalCategory.ExternalProduct TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] (F : C ⥤ ModuleCat.{w} k)
local notation "H" => End F
local notation "T₂" => End F ⊗[k] End F
local notation "T₃" => End F ⊗[k] (End F ⊗[k] End F)
attribute [local instance] tripleRing tripleAlgebra

open QuasiBialgebra MonoidalPreadditive

variable [FiniteAbelianCategory k C] (J : QuasiFiberStructure k F)

local notation "δ" => AlgHom.toLinearMap (quasiComul k F J)
local notation "Φ" => Units.val (quasiAssociator k F J)

/-- The two products of operators in (5.22) follow the two paths around
the pentagon of C. Only the tensor and unit isomorphisms are given on F. -/
theorem quasiAssociator_pentagon :
    ((δ).lTensor H |>.lTensor H) Φ * deltaFirst δ Φ =
      ((1 : H) ⊗ₜ[k] Φ) * deltaMiddle δ Φ * appendOne Φ := by
  let := J.base.linear
  let := J.base.preservesFiniteLimits
  let := J.base.finite
  let := F.additive_of_preserves_binary_products
  apply quad_ext k F
  intro W X Y Z
  rw [quadApp_mul, quadApp_mul, quadApp_mul, quadApp_deltaFirst, quadApp_deltaLast,
    quadApp_append, quadApp_deltaMiddle, quadApp_prepend]
  simp only [quasiAssociator_app]
  exact quasiAssociatorIso_pentagon k F J W X Y Z

end CatLib.FiberEnd
