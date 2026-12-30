/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:15:09 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurHaar

/-! # Balance and multiplicativity of the Frobenius closure

Convolution with the ordinary identity is a regular module map.
It is scalar by connectedness. Associativity then equates the
left and right closure and gives its multiplicativity up to the
squared length of the algebra unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj CStarCategory
open MonoidalPreadditive MonoidalLinear Limits
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [CStarCategory C] {A : C} [MonObj A] (s : ScalarUnit C)
  (frob : IsBimoduleComultiplication (dagger μ[A]))
include frob

theorem right_linear (x : A ⟶ A) :
    μ[A] ≫ convolution x (𝟙 A) = convolution x (𝟙 A) ▷ A ≫ μ[A] := by
  rw [convolution,tensorHom_id,← assoc,frob.2,assoc,assoc,
    whisker_exchange_assoc,← assoc (α_ A A A).hom,← associator_naturality_left,
    comp_whiskerRight,comp_whiskerRight,assoc,assoc,assoc,MonObj.mul_assoc]

theorem left_linear (x : A ⟶ A) :
    μ[A] ≫ convolution (𝟙 A) x = A ◁ convolution (𝟙 A) x ≫ μ[A] := by
  rw [convolution,id_tensorHom,← assoc,frob.1,assoc,assoc,
    ← whisker_exchange_assoc,← assoc (α_ A A A).inv,← associator_inv_naturality_right,
    whiskerLeft_comp,whiskerLeft_comp,assoc,assoc,MonObj.mul_assoc,
    Iso.inv_hom_id_assoc,assoc]

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] (h : Module.finrank ℂ (𝟙_ C ⟶ A) = 1)
  (n : η[A] ≠ 0)
include h n
theorem convolution_id (x : A ⟶ A) :
    convolution x (𝟙 A) = (haar s A x / mass s A) • 𝟙 A := by
  apply (cancel_epi (λ_ A).hom).mp
  rw [← MonObj.one_mul,assoc,right_linear frob,← assoc,← comp_whiskerRight,
    vector_action s h n,smul_whiskerRight,Linear.smul_comp,Linear.comp_smul,comp_id]
  rfl

theorem id_convolution (x : A ⟶ A) :
    convolution (𝟙 A) x = (rightHaar s A x / mass s A) • 𝟙 A := by
  apply (cancel_epi (ρ_ A).hom).mp
  rw [← MonObj.mul_one,assoc,left_linear frob,← assoc,← whiskerLeft_comp,
    vector_action s h n,whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul,comp_id]
  rfl

variable [UnitaryMonoidalCategory C]
theorem balance (x : A ⟶ A) : haar s A x = rightHaar s A x := by
  have r := rightHaar_pos s frob (x := 𝟙 A)
    (fun z => n (by rw [← comp_id η[A],z,comp_zero]))
  rw [DaggerCategory.dagger_id,id_comp] at r
  have eq := convolution_assoc (𝟙 A) x (𝟙 A)
  rw [convolution_id s frob h n x,id_convolution s frob h n x,
    smul_convolution,convolution_smul] at eq
  have e : convolution (𝟙 A) (𝟙 A) ≠ 0 := by
    intro z
    apply r.ne'
    change dirac s A (convolution (𝟙 A) (𝟙 A)) = 0
    rw [z,map_zero]
  exact (div_left_inj' (mass_pos s n).ne').mp (smul_left_injective ℂ e eq.symm)

theorem haar_positive {x : A ⟶ A} (nx : x ≠ 0) : 0 < haar s A (x ≫ dagger x) := by
  rw [balance s frob h n]
  exact rightHaar_pos s frob nx

theorem haar_product (x y : A ⟶ A) :
    haar s A (convolution x y) = haar s A x * haar s A y / mass s A := by
  change dirac s A (convolution (convolution x y) (𝟙 A)) = _
  rw [convolution_assoc,convolution_id s frob h n y,convolution_smul,map_smul,
    smul_eq_mul,div_mul_eq_mul_div,mul_comm (haar s A y)]
  rfl

theorem plancherel (x y : A ⟶ A) :
    dirac s A (convolution (reflect frob x) y) = haar s A (y ≫ dagger x) := by
  rw [plancherel_right,balance s frob h n]

omit h in
theorem dirac_cyclic (hc : Commuting A) (x y : A ⟶ A) :
    dirac s A (convolution x y) = dirac s A (convolution y x) := by
  conv => lhs; arg 2; arg 1; rw [← reflect_reflect frob x]
  rw [plancherel s frob (connected_of_commuting s hc n) n]
  conv_rhs => arg 2; arg 2; rw [← reflect_reflect frob x]
  rw [plancherel_left,hc]

end CatLib.QuantumSchur
