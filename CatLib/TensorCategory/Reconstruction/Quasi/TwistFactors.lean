/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:39:47 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.Twist

/-! # The four two-tensor maps in the associator twist (EGNO 5.12.6)

On the three fibers, the two factors on each side of the associator combine
to the change of the corresponding comparison map of diagram (5.20).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd
open CategoryTheory MonoidalCategory MonoidalPreadditive
open scoped TensorProduct MonoidalCategory.ExternalProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{w} k)
local notation "H" => End F
local notation "T₂" => End F ⊗[k] End F
local notation "T₃" => End F ⊗[k] (End F ⊗[k] End F)

variable (X Y Z : C)
local notation "A" => α_ (F.obj X) (F.obj Y) (F.obj Z)

theorem tripleApp_mul (a b : T₃) :
    (tripleEndAlgHom k F (a * b)).asHom.app (X, Y, Z) =
      (tripleEndAlgHom k F b).asHom.app (X, Y, Z) ≫
      (tripleEndAlgHom k F a).asHom.app (X, Y, Z) := by
  rw [map_mul]
  rfl

/-- The first two legs act on the left parenthesization. -/
theorem tripleApp_firstTwo (t : T₂) :
    (tripleEndAlgHom k F (TensorLeg.firstTwo t)).asHom.app (X, Y, Z) =
      (A).inv ≫ ((externalEndAlgHom k F F t).asHom.app (X, Y) ▷ F.obj Z) ≫ (A).hom := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    change (tripleEndAlgHom k F (a ⊗ₜ[k] (b ⊗ₜ[k] (1 : H)))).asHom.app (X, Y, Z) = _
    rw [tripleEndAlgHom_tmul_app, externalEndAlgHom_tmul_app, ← tensorHom_id,
      ← associator_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  | add a b ha hb =>
    rw [map_add, tripleApp_add, ha, hb, pairApp_add, add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add]

/-- The last two legs act on the right parenthesization. -/
theorem tripleApp_lastTwo (t : T₂) :
    (tripleEndAlgHom k F (TensorLeg.lastTwo t)).asHom.app (X, Y, Z) =
      F.obj X ◁ (externalEndAlgHom k F F t).asHom.app (Y, Z) := by
  change (tripleEndAlgHom k F ((1 : H) ⊗ₜ[k] t)).asHom.app (X, Y, Z) = _
  rw [tripleEndAlgHom, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    externalEndAlgHom_tmul_app, AlgHom.id_apply]
  exact id_tensorHom _ _

variable [MonoidalCategory C] [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
  (J K : QuasiFiberStructure k F)
local notation "Δ" => quasiComul k F J
local notation "T" => quasiTwist k F J K

/-- Applying the coproduct on the first leg groups the first two objects. -/
theorem tripleApp_deltaFirst (t : T₂) :
    (tripleEndAlgHom k F (TensorLeg.deltaFirst Δ t)).asHom.app (X, Y, Z) =
      (A).inv ≫ ((J.tensorIso.app (X, Y)).hom ▷ F.obj Z) ≫
      (externalEndAlgHom k F F t).asHom.app (X ⊗ Y, Z) ≫
      ((J.tensorIso.app (X, Y)).inv ▷ F.obj Z) ≫ (A).hom := by
  apply ModuleCat.MonoidalCategory.tensor_ext₃
  intro x y z
  refine (tripleEndAlgHom_apply k F _ (X := X) (Y := Y) (Z := Z) x y z).symm.trans ?_
  change TensorProduct.map (endEvaluation F X x)
      (TensorProduct.map (endEvaluation F Y y) (endEvaluation F Z z))
      (TensorProduct.assoc k H H H ((Δ).toLinearMap.rTensor H t)) = _
  rw [TensorProduct.map_map_assoc, eval_quasi_left_iterate,
    ← externalEndEvaluation_comp F F (P := X ⊗ Y) (Q := Z)
      ((J.tensorIso.hom.app (X, Y)).hom (x ⊗ₜ[k] y)) z]
  rfl

/-- Applying the coproduct on the second leg groups the last two objects. -/
theorem tripleApp_deltaLast (t : T₂) :
    (tripleEndAlgHom k F (TensorLeg.deltaLast Δ t)).asHom.app (X, Y, Z) =
      (F.obj X ◁ (J.tensorIso.app (Y, Z)).hom) ≫
      (externalEndAlgHom k F F t).asHom.app (X, Y ⊗ Z) ≫
      (F.obj X ◁ (J.tensorIso.app (Y, Z)).inv) := by
  apply ModuleCat.MonoidalCategory.tensor_ext₃
  intro x y z
  refine (tripleEndAlgHom_apply k F _ (X := X) (Y := Y) (Z := Z) x y z).symm.trans ?_
  change TensorProduct.map (endEvaluation F X x)
      (TensorProduct.map (endEvaluation F Y y) (endEvaluation F Z z))
      ((Δ).toLinearMap.lTensor H t) = _
  rw [eval_quasi_right_iterate,
    ← externalEndEvaluation_comp F F (P := X) (Q := Y ⊗ Z)
      x ((J.tensorIso.hom.app (Y, Z)).hom (y ⊗ₜ[k] z))]
  rfl

omit [FiniteAbelianCategory k C] in
private theorem relativeTwist_app (U V : C) :
    (J.twist K).hom.app (U, V) = (K.tensorIso.app (U, V)).hom ≫
      (J.tensorIso.app (U, V)).inv := rfl

/-- The product of the left-leg factors changes the left comparison of (5.20). -/
theorem twist_left_factors :
    (tripleEndAlgHom k F (TensorLeg.deltaFirst Δ (T).val * TensorLeg.firstTwo (T).val)).asHom.app
        (X, Y, Z) =
      (A).inv ≫ (quasiLeftTriple k F K X Y Z).hom ≫ (quasiLeftTriple k F J X Y Z).inv ≫
      (A).hom := by
  rw [tripleApp_mul, tripleApp_firstTwo, tripleApp_deltaFirst, quasiTwist_app, quasiTwist_app]
  simp only [relativeTwist_app, quasiLeftTriple, Iso.trans_hom, Iso.trans_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, comp_whiskerRight, Category.assoc,
    Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]

/-- The product of the right-leg factors changes the right comparison of (5.20). -/
theorem twist_right_factors :
    (tripleEndAlgHom k F (TensorLeg.deltaLast Δ (T).val * TensorLeg.lastTwo (T).val)).asHom.app
        (X, Y, Z) =
      (quasiRightTriple k F K X Y Z).hom ≫ (quasiRightTriple k F J X Y Z).inv := by
  rw [tripleApp_mul, tripleApp_lastTwo, tripleApp_deltaLast, quasiTwist_app, quasiTwist_app]
  simp only [relativeTwist_app, quasiRightTriple, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerLeft_comp, Category.assoc,
    whiskerLeft_inv_hom_assoc]

end CatLib.FiberEnd
