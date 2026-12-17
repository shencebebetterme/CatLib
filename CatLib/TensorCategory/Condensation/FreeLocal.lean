/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 02:44:35 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.LocalModules
public import CatLib.CategoryTheory.Monoidal.Centralizer.Tensor

/-! # When a free module is local

For a commutative algebra `A`, the free module `X ⊗ A` is local precisely when
`c_{A,X} c_{X,A} = id`. See Davydov–Müger–Nikshych–Ostrik, Lemma 3.15.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory MonObj
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (A : C) [MonObj A] [IsCommMonObj A] (X : C)

/-- Free induction `F(X) = X ⊗ A` is dyslectic iff `X` centralizes `A`. -/
theorem isLocalModule_free_iff : IsLocalModule A ((rightModuleMonad A).free.obj X) ↔ Centralizes X A := by
  let T := rightModuleMonad A
  constructor
  · intro loc
    have h := congrArg (T.η.app X ▷ A ≫ ·) loc
    change T.η.app X ▷ A ≫ (doubleBraiding (T.obj X) A).hom ≫ T.μ.app X =
      T.η.app X ▷ A ≫ T.μ.app X at h
    have unit : T.η.app X ▷ A ≫ T.μ.app X = 𝟙 _ := T.right_unit X
    rw [doubleBraiding_naturality_left_assoc, unit, Category.comp_id] at h
    exact h
  · intro h
    change ((β_ (X ⊗ A) A).hom ≫ (β_ A (X ⊗ A)).hom) ≫
      ((α_ X A A).hom ≫ X ◁ μ[A]) = (α_ X A A).hom ≫ X ◁ μ[A]
    rw [braiding_tensor_left_hom, braiding_tensor_right_hom, (centralizes_iff_braiding X A).mp h]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight_assoc,
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp, ← whiskerLeft_comp, IsCommMonObj.mul_comm]

end CatLib
