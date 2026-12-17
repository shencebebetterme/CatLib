/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:25:26 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Comultiplication
public import CatLib.TensorCategory.Reconstruction.Quasi.AssociatorEvaluation
public import CatLib.TensorCategory.Reconstruction.Quasi.AssociatorIso

/-! # The two iterated coproducts on three fibers (EGNO 5.12.4)

The two iterates give the components of the natural endomorphism on
differently parenthesized tensor products. Conjugate each component by
the corresponding vertical side of diagram (5.20), writing both operators
on the right-associated tensor product of vector spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd
open CategoryTheory MonoidalCategory
open scoped TensorProduct MonoidalCategory.ExternalProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F)
local notation "Δ" => quasiComul k F J
local notation "H" => End F

/-- Evaluate the first coproduct in the left pair, keeping the other leg fixed. -/
theorem eval_quasi_left_iterate {X Y Z : C} (x : F.obj X) (y : F.obj Y) (z : F.obj Z)
    (t : H ⊗[k] H) :
    TensorProduct.map (TensorProduct.map (endEvaluation F X x) (endEvaluation F Y y))
        (endEvaluation F Z z) ((Δ).toLinearMap.rTensor H t) =
      ((J.tensorIso.inv.app (X, Y)) ▷ F.obj Z).hom
        (TensorProduct.map (endEvaluation F (X ⊗ Y) ((J.tensorIso.hom.app (X, Y)).hom (x ⊗ₜ[k] y)))
          (endEvaluation F Z z) t) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.map_tmul,
      TensorProduct.map_tmul, quasiComul_apply]
    rfl

/-- Evaluate the first coproduct in the right pair, keeping the other leg fixed. -/
theorem eval_quasi_right_iterate {X Y Z : C} (x : F.obj X) (y : F.obj Y) (z : F.obj Z)
    (t : H ⊗[k] H) :
    TensorProduct.map (endEvaluation F X x)
        (TensorProduct.map (endEvaluation F Y y) (endEvaluation F Z z))
        ((Δ).toLinearMap.lTensor H t) =
      (F.obj X ◁ J.tensorIso.inv.app (Y, Z)).hom
        (TensorProduct.map (endEvaluation F X x)
          (endEvaluation F (Y ⊗ Z) ((J.tensorIso.hom.app (Y, Z)).hom (y ⊗ₜ[k] z))) t) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.map_tmul,
      TensorProduct.map_tmul, quasiComul_apply]
    rfl

/-- The left iterate, reassociated to act on the common space of three fibers. -/
theorem quasi_left_iterate_app (a : H) (X Y Z : C) :
    (tripleEndAlgHom k F (TensorProduct.assoc k H H H
      ((Δ).toLinearMap.rTensor H (Δ a)))).asHom.app (X, Y, Z) =
    (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫
      (quasiLeftTriple k F J X Y Z).hom ≫ a.asHom.app ((X ⊗ Y) ⊗ Z) ≫
      (quasiLeftTriple k F J X Y Z).inv ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom := by
  apply ModuleCat.MonoidalCategory.tensor_ext₃
  intro x y z
  refine (tripleEndAlgHom_apply k F _ (X := X) (Y := Y) (Z := Z) x y z).symm.trans ?_
  rw [TensorProduct.map_map_assoc, eval_quasi_left_iterate, quasiComul_apply]
  rfl

/-- The right iterate on the same space of three fibers. -/
theorem quasi_right_iterate_app (a : H) (X Y Z : C) :
    (tripleEndAlgHom k F ((Δ).toLinearMap.lTensor H (Δ a))).asHom.app (X, Y, Z) =
    (quasiRightTriple k F J X Y Z).hom ≫ a.asHom.app (X ⊗ (Y ⊗ Z)) ≫
      (quasiRightTriple k F J X Y Z).inv := by
  apply ModuleCat.MonoidalCategory.tensor_ext₃
  intro x y z
  refine (tripleEndAlgHom_apply k F _ (X := X) (Y := Y) (Z := Z) x y z).symm.trans ?_
  rw [eval_quasi_right_iterate, quasiComul_apply]
  rfl

/-- Naturality of a natural endomorphism at the associator in the source
gives the intertwining identity, before cancelling the invertible associator. -/
theorem quasi_iterates_intertwine (a : H) (X Y Z : C) :
    (quasiAssociatorIso k F J X Y Z).hom ≫
      (tripleEndAlgHom k F ((Δ).toLinearMap.lTensor H (Δ a))).asHom.app (X, Y, Z) =
    (tripleEndAlgHom k F (TensorProduct.assoc k H H H
      ((Δ).toLinearMap.rTensor H (Δ a)))).asHom.app (X, Y, Z) ≫
      (quasiAssociatorIso k F J X Y Z).hom := by
  rw [quasi_right_iterate_app, quasi_left_iterate_app]
  simp only [quasiAssociatorIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  rw [a.asHom.naturality_assoc]

/-- Any invertible three-tensor acting as in (5.20) conjugates the two
iterated coproducts. No normalization of the unit constraints is needed. -/
theorem quasi_coassoc_of_app (Φ : (H ⊗[k] (H ⊗[k] H))ˣ)
    (hΦ : ∀ X Y Z : C, (tripleEndAlgHom k F Φ.val).asHom.app (X, Y, Z) =
      (quasiAssociatorIso k F J X Y Z).hom) (a : H) :
    (Δ).toLinearMap.lTensor H (Δ a) =
      Φ.val * TensorProduct.assoc k H H H ((Δ).toLinearMap.rTensor H (Δ a)) * (Φ⁻¹).val := by
  let := J.base.linear
  let := J.base.preservesFiniteLimits
  let := J.base.finite
  let := F.additive_of_preserves_binary_products
  rw [Units.eq_mul_inv_iff_mul_eq]
  apply (tripleEndAlgEquiv k F).injective
  change tripleEndAlgHom k F (_ * _) = tripleEndAlgHom k F (_ * _)
  rw [map_mul, map_mul]
  refine End.ext (NatTrans.ext (funext fun (X, Y, Z) => ?_))
  change (tripleEndAlgHom k F Φ.val).asHom.app (X, Y, Z) ≫
      (tripleEndAlgHom k F ((Δ).toLinearMap.lTensor H (Δ a))).asHom.app (X, Y, Z) =
    (tripleEndAlgHom k F (TensorProduct.assoc k H H H
      ((Δ).toLinearMap.rTensor H (Δ a)))).asHom.app (X, Y, Z) ≫
      (tripleEndAlgHom k F Φ.val).asHom.app (X, Y, Z)
  rw [hΦ]
  exact quasi_iterates_intertwine k F J a X Y Z

end CatLib.FiberEnd
