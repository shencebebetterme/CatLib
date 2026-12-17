/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:25:39 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.AssociatorEvaluation
public import CatLib.TensorCategory.Reconstruction.Quasi.AssociatorIso

/-! # The associator of a reconstructed quasi-bialgebra (EGNO 5.12.4)

Transport the natural automorphism of the triple external product back
through the algebra equivalence. Its inverse is transported at the same
time, so the resulting three-tensor is a unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory MonoidalCategory
open scoped MonoidalCategory.ExternalProduct TensorProduct

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F)

local notation "T" => End F ⊗[k] (End F ⊗[k] End F)

/-- The unit `Φ` determined by diagram (5.20). Its construction does not
require the tensor comparison to be normalized or associative. -/
def quasiAssociator : (T)ˣ := by
  let := J.base.linear
  let := J.base.preservesFiniteLimits
  let := J.base.finite
  let := F.additive_of_preserves_binary_products
  exact Units.mapEquiv (tripleEndAlgEquiv k F).symm.toMulEquiv
    ((Aut.unitsEndEquivAut _).symm (.of (quasiAssociatorNatIso k F J)))

/-- The action of the reconstructed unit is the specified natural isomorphism. -/
theorem tripleEnd_quasiAssociator :
    tripleEndAlgHom k F (quasiAssociator k F J).val = End.of (quasiAssociatorNatIso k F J).hom := by
  let := J.base.linear
  let := J.base.preservesFiniteLimits
  let := J.base.finite
  let := F.additive_of_preserves_binary_products
  exact (tripleEndAlgEquiv k F).apply_symm_apply (End.of (quasiAssociatorNatIso k F J).hom)

theorem tripleEnd_quasiAssociator_inv :
    tripleEndAlgHom k F (quasiAssociator k F J).inv = End.of (quasiAssociatorNatIso k F J).inv := by
  let := J.base.linear
  let := J.base.preservesFiniteLimits
  let := J.base.finite
  let := F.additive_of_preserves_binary_products
  exact (tripleEndAlgEquiv k F).apply_symm_apply (End.of (quasiAssociatorNatIso k F J).inv)

theorem quasiAssociator_app (X Y Z : C) :
    (tripleEndAlgHom k F (quasiAssociator k F J).val).asHom.app (X, Y, Z) =
      (quasiAssociatorIso k F J X Y Z).hom := by
  rw [tripleEnd_quasiAssociator]
  rfl

theorem quasiAssociator_inv_app (X Y Z : C) :
    (tripleEndAlgHom k F (quasiAssociator k F J).inv).asHom.app (X, Y, Z) =
      (quasiAssociatorIso k F J X Y Z).inv := by
  rw [tripleEnd_quasiAssociator_inv]
  rfl

/-- Formula (5.20) on pure tensors with the right-associated convention. -/
theorem quasiAssociator_apply {X Y Z : C} (x : F.obj X) (y : F.obj Y) (z : F.obj Z) :
    TensorProduct.map (endEvaluation F X x)
      (TensorProduct.map (endEvaluation F Y y) (endEvaluation F Z z)) (quasiAssociator k F J).val =
    (quasiAssociatorIso k F J X Y Z).hom.hom (x ⊗ₜ[k] (y ⊗ₜ[k] z)) := by
  rw [tripleEndAlgHom_apply, quasiAssociator_app]

theorem quasiAssociator_inv_apply {X Y Z : C} (x : F.obj X) (y : F.obj Y) (z : F.obj Z) :
    TensorProduct.map (endEvaluation F X x)
      (TensorProduct.map (endEvaluation F Y y) (endEvaluation F Z z)) (quasiAssociator k F J).inv =
    (quasiAssociatorIso k F J X Y Z).inv.hom (x ⊗ₜ[k] (y ⊗ₜ[k] z)) := by
  rw [tripleEndAlgHom_apply, quasiAssociator_inv_app]

/-- The original diagram (5.20) commutes with the left-associated source. -/
@[reassoc]
theorem quasiAssociator_diagram (X Y Z : C) :
    (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
      (tripleEndAlgHom k F (quasiAssociator k F J).val).asHom.app (X, Y, Z) ≫
        (quasiRightTriple k F J X Y Z).hom =
      (quasiLeftTriple k F J X Y Z).hom ≫ F.map (α_ X Y Z).hom := by
  rw [quasiAssociator_app, quasiAssociatorIso_compare, Iso.hom_inv_id_assoc]

end CatLib.FiberEnd
