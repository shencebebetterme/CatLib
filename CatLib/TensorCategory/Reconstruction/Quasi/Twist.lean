/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:35:54 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.Bialgebra
public import CatLib.TensorCategory.Reconstruction.Quasi.TwistNormalization
public import CatLib.HopfAlgebra.Quantum.UniversalRMatrix

/-! # Reconstructing the twist between two quasi-fiber structures (EGNO 5.12.6)

The natural automorphism of Definition 5.12.2 is an invertible two-tensor
by EGNO 1.8.15. It conjugates the two coproducts. When both structures are
normalized using the same unit map, the two-tensor is normalized as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd
open CategoryTheory MonoidalCategory
open scoped TensorProduct MonoidalCategory.ExternalProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] (F : C ⥤ ModuleCat.{w} k) (J K : QuasiFiberStructure k F)
local notation "H" => End F
local notation "T₂" => End F ⊗[k] End F

/-- The relative twist on the external product presentation of the fibers. -/
def quasiTwistIso : F ⊠ F ≅ F ⊠ F :=
  externalTensorIso k F K.tensorIso ≪≫ (externalTensorIso k F J.tensorIso).symm

theorem quasiTwistIso_app (X Y : C) :
    (quasiTwistIso k F J K).hom.app (X, Y) = (J.twist K).hom.app (X, Y) := rfl

theorem quasiCounit_eq_of_unit (hu : J.unitIso = K.unitIso) :
    quasiCounit k F J = quasiCounit k F K := by
  unfold quasiCounit quasiUnitEquiv
  rw [hu]

variable [FiniteAbelianCategory k C]

/-- EGNO 5.12.2 as an actual unit of the tensor square, with order J⁻¹K. -/
def quasiTwist : (T₂)ˣ := by
  let := J.base.linear
  let := J.base.preservesFiniteLimits
  let := J.base.finite
  let := F.additive_of_preserves_binary_products
  exact Units.mapEquiv (externalEndAlgEquiv k F F).symm.toMulEquiv
    ((Aut.unitsEndEquivAut _).symm (.of (quasiTwistIso k F J K)))

local notation "T" => quasiTwist k F J K

theorem externalEnd_quasiTwist :
    externalEndAlgHom k F F (T).val = End.of (quasiTwistIso k F J K).hom := by
  let := J.base.linear
  let := J.base.preservesFiniteLimits
  let := J.base.finite
  let := F.additive_of_preserves_binary_products
  exact (externalEndAlgEquiv k F F).apply_symm_apply (End.of (quasiTwistIso k F J K).hom)

theorem quasiTwist_app (X Y : C) :
    (externalEndAlgHom k F F (T).val).asHom.app (X, Y) = (J.twist K).hom.app (X, Y) := by
  rw [externalEnd_quasiTwist]
  rfl

theorem quasiTwist_apply {X Y : C} (x : F.obj X) (y : F.obj Y) :
    TensorProduct.map (endEvaluation F X x) (endEvaluation F Y y) (T).val =
      ((J.twist K).hom.app (X, Y)).hom (x ⊗ₜ[k] y) := by
  rw [← externalEndEvaluation_comp F F x y]
  change ((externalEndAlgHom k F F (T).val).asHom.app (X, Y)).hom (x ⊗ₜ[k] y) = _
  rw [quasiTwist_app]
  rfl

/-- The two coproducts are conjugate even before imposing normalization. -/
theorem quasiComul_twist (a : H) :
    quasiComul k F K a = (T⁻¹).val * quasiComul k F J a * (T).val := by
  let := J.base.linear
  let := J.base.preservesFiniteLimits
  let := J.base.finite
  let := F.additive_of_preserves_binary_products
  rw [mul_assoc, Units.eq_inv_mul_iff_mul_eq]
  apply (externalEndAlgEquiv k F F).injective
  change externalEndAlgHom k F F (_ * _) = externalEndAlgHom k F F (_ * _)
  rw [map_mul, map_mul]
  refine End.ext (NatTrans.ext (funext fun (X, Y) => ?_))
  change (externalEndAlgHom k F F (quasiComul k F K a)).asHom.app (X, Y) ≫
      (externalEndAlgHom k F F (T).val).asHom.app (X, Y) =
    (externalEndAlgHom k F F (T).val).asHom.app (X, Y) ≫
      (externalEndAlgHom k F F (quasiComul k F J a)).asHom.app (X, Y)
  rw [quasiComul_pair, quasiComul_pair, quasiTwist_app]
  change ((K.tensorIso.app (X, Y)).hom ≫ _ ≫ (K.tensorIso.app (X, Y)).inv) ≫
      ((K.tensorIso.app (X, Y)).hom ≫ (J.tensorIso.app (X, Y)).inv) =
    ((K.tensorIso.app (X, Y)).hom ≫ (J.tensorIso.app (X, Y)).inv) ≫ _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

variable (hJ : J.IsNormalized) (hK : K.IsNormalized) (hu : J.unitIso = K.unitIso)
include hJ hK hu

/-- The relative twist contracts to the identity in the first leg. -/
theorem quasiTwist_counit_left :
    TensorProduct.lid k H ((quasiCounit k F J).toLinearMap.rTensor H (T).val) = 1 := by
  apply counit_left_of_unit k F (quasiUnitEquiv k F J)
  intro X x
  rw [quasiTwist_apply, QuasiFiberStructure.twist_app_unit_left hJ hK hu]
  rfl

/-- The relative twist contracts to the identity in the second leg. -/
theorem quasiTwist_counit_right :
    TensorProduct.rid k H ((quasiCounit k F J).toLinearMap.lTensor H (T).val) = 1 := by
  apply counit_right_of_unit k F (quasiUnitEquiv k F J)
  intro X x
  rw [quasiTwist_apply, QuasiFiberStructure.twist_app_unit_right hJ hK hu]
  rfl

/-- The normalized twist of EGNO 5.12.6, bundled for the reconstructed quasi-bialgebra. -/
def normalizedTwist : (quasiBialgebra k F J hJ).Twist where
  J := T
  counit_left := quasiTwist_counit_left k F J K hJ hK hu
  counit_right := quasiTwist_counit_right k F J K hJ hK hu

theorem normalizedTwist_twistedDelta :
    (normalizedTwist k F J K hJ hK hu).twistedDelta = quasiComul k F K :=
  AlgHom.ext fun a => (quasiComul_twist k F J K a).symm

end CatLib.FiberEnd
