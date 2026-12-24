/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:09:28 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.ConnectedSchur

/-! # The convolution algebra of a dagger monoid

The unit of convolution is the endomorphism `η η†`. Its ordinary
square records the squared length of the algebra unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj MonoidalLinear MonoidalPreadditive
open CStarCategory UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
    [MonoidalCategory C] [UnitaryMonoidalCategory C] {A : C} [MonObj A]

def convolutionUnit (A : C) [MonObj A] : A ⟶ A := dagger η[A] ≫ η[A]

omit [UnitaryMonoidalCategory C] in
theorem unit_dagger (A : C) [MonObj A] :
    dagger (convolutionUnit A) = convolutionUnit A := by simp [convolutionUnit]

theorem convolution_assoc (x y z : A ⟶ A) :
    convolution (convolution x y) z = convolution x (convolution y z) := by
  let := daggerComonObj A
  have e : dagger μ[A] ≫ A ◁ dagger μ[A] =
      dagger μ[A] ≫ dagger μ[A] ▷ A ≫ (α_ A A A).hom := ComonObj.comul_assoc A
  calc
    _ = dagger μ[A] ≫ dagger μ[A] ▷ A ≫ ((x ⊗ₘ y) ⊗ₘ z) ≫ μ[A] ▷ A ≫ μ[A] := by
      rw [← tensorHom_id,← tensorHom_id,tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc,id_comp,comp_id,convolution,convolution,assoc]
    _ = dagger μ[A] ≫ A ◁ dagger μ[A] ≫ (x ⊗ₘ (y ⊗ₘ z)) ≫ A ◁ μ[A] ≫ μ[A] := by
      rw [MonObj.mul_assoc,associator_naturality_assoc,← reassoc_of% e]
    _ = _ := by
      rw [← id_tensorHom,← id_tensorHom,tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc,id_comp,comp_id,convolution,convolution,assoc]

theorem unit_convolution (x : A ⟶ A) : convolution (convolutionUnit A) x = x := by
  let := daggerComonObj A
  have h : dagger μ[A] ≫ dagger η[A] ▷ A = (λ_ A).inv := ComonObj.counit_comul A
  rw [convolution,convolutionUnit,MonoidalCategory.tensorHom_def,comp_whiskerRight,assoc,
    assoc,← whisker_exchange_assoc,MonObj.one_mul,← assoc,h,leftUnitor_naturality,Iso.inv_hom_id_assoc]

theorem convolution_unit (x : A ⟶ A) : convolution x (convolutionUnit A) = x := by
  let := daggerComonObj A
  have h : dagger μ[A] ≫ A ◁ dagger η[A] = (ρ_ A).inv := ComonObj.comul_counit A
  rw [convolution,convolutionUnit,MonoidalCategory.tensorHom_def',whiskerLeft_comp,assoc,
    assoc,whisker_exchange_assoc,MonObj.mul_one,← assoc,h,rightUnitor_naturality,Iso.inv_hom_id_assoc]

theorem convolution_unit_unique {u : A ⟶ A}
    (h : ∀ x, convolution u x = x) : u = convolutionUnit A :=
  (convolution_unit u).symm.trans (h _)

theorem dagger_convolution (x y : A ⟶ A) :
    dagger (convolution x y) = convolution (dagger x) (dagger y) := by
  simp only [convolution,DaggerCategory.dagger_comp,tensor_dagger,DaggerCategory.dagger_dagger,assoc]

omit [UnitaryMonoidalCategory C]
variable [MonoidalPreadditive C]
theorem add_convolution (x y z : A ⟶ A) :
    convolution (x+y) z = convolution x z + convolution y z := by
  simp only [convolution,MonoidalCategory.tensorHom_def,add_whiskerRight,
    Preadditive.add_comp,Preadditive.comp_add]

theorem convolution_add (x y z : A ⟶ A) :
    convolution x (y+z) = convolution x y + convolution x z := by
  simp only [convolution,MonoidalCategory.tensorHom_def,whiskerLeft_add,
    Preadditive.add_comp,Preadditive.comp_add]

variable [MonoidalLinear ℂ C]
theorem smul_convolution (r : ℂ) (x y : A ⟶ A) :
    convolution (r • x) y = r • convolution x y := by
  simp only [convolution,MonoidalCategory.tensorHom_def,smul_whiskerRight,
    Linear.smul_comp,Linear.comp_smul]

theorem convolution_smul (r : ℂ) (x y : A ⟶ A) :
    convolution x (r • y) = r • convolution x y := by
  simp only [convolution,MonoidalCategory.tensorHom_def,whiskerLeft_smul,
    Linear.smul_comp,Linear.comp_smul]

def product (A : C) [MonObj A] : (A ⟶ A) →ₗ[ℂ] (A ⟶ A) →ₗ[ℂ] (A ⟶ A) :=
  LinearMap.mk₂ ℂ convolution add_convolution smul_convolution convolution_add convolution_smul

end CatLib.QuantumSchur
