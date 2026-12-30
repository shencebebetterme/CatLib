/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:14:27 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurDual
public import CatLib.TensorCategory.Condensation.SchurScalar

/-! # Haar and Dirac functionals of a Frobenius object

Closing an endomorphism on either side is the Dirac functional on
its convolution with the identity. Transposition across the cup
computes the two Plancherel pairings.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj CStarCategory UnitaryMonoidalCategory
open MonoidalPreadditive MonoidalLinear Limits
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [CStarCategory C] [UnitaryMonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (s : ScalarUnit C) {A : C} [MonObj A]

def mass (s : ScalarUnit C) (A : C) [MonObj A] : ℂ := scalar s (η[A] ≫ dagger η[A])

def dirac (s : ScalarUnit C) (A : C) [MonObj A] : (A ⟶ A) →ₗ[ℂ] ℂ where
  toFun x := scalar s (η[A] ≫ x ≫ dagger η[A])
  map_add' _ _ := by simp only [Preadditive.add_comp,Preadditive.comp_add,map_add]
  map_smul' _ _ := by simp only [Linear.smul_comp,Linear.comp_smul,map_smul,RingHom.id_apply]

omit [UnitaryMonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem dirac_unit (A : C) [MonObj A] : dirac s A (𝟙 A) = mass s A := by
  simp [dirac,mass]

omit [UnitaryMonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem mass_pos (n : η[A] ≠ 0) : 0 < mass s A := scalar_square s n

omit [UnitaryMonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem vector_action (h : Module.finrank ℂ (𝟙_ C ⟶ A) = 1) (n : η[A] ≠ 0) (x : A ⟶ A) :
    η[A] ≫ x = (dirac s A x / mass s A) • η[A] := by
  obtain ⟨c,e⟩ := (finrank_eq_one_iff_of_nonzero' _ n).mp h (η[A] ≫ x)
  change η[A] ≫ x = (scalar s (η[A] ≫ x ≫ dagger η[A]) / scalar s (η[A] ≫ dagger η[A])) • η[A]
  rw [← assoc,← e,Linear.smul_comp,map_smul,smul_eq_mul,mul_div_cancel_right₀ _ (scalar_square s n).ne']

omit [UnitaryMonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem dirac_convolutionUnit (A : C) [MonObj A] :
    dirac s A (convolutionUnit A) = mass s A * mass s A := by
  change scalar s (η[A] ≫ (dagger η[A] ≫ η[A]) ≫ dagger η[A]) = _
  rw [assoc,← assoc]
  conv_lhs => arg 2; lhs; rw [← scalar_eq s (η[A] ≫ dagger η[A])]
  rw [Linear.smul_comp,id_comp,map_smul,smul_eq_mul]
  rfl

def haar (s : ScalarUnit C) (A : C) [MonObj A] := (dirac s A).comp ((product A).flip (𝟙 A))

def rightHaar (s : ScalarUnit C) (A : C) [MonObj A] := (dirac s A).comp (product A (𝟙 A))

omit [UnitaryMonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem dirac_product (x y : A ⟶ A) :
    dirac s A (convolution x y) = scalar s (cup A ≫ (x ⊗ₘ y) ≫ dagger (cup A)) := by
  rw [cup_dagger,cup,assoc]
  simp [dirac,convolution,assoc]

omit [UnitaryMonoidalCategory C] in
theorem haar_apply (x : A ⟶ A) :
    haar s A x = scalar s (cup A ≫ x ▷ A ≫ dagger (cup A)) := by
  change dirac s A (convolution x (𝟙 A)) = _
  rw [dirac_product,tensorHom_id]

omit [UnitaryMonoidalCategory C] in
theorem rightHaar_apply (x : A ⟶ A) :
    rightHaar s A x = scalar s (cup A ≫ A ◁ x ≫ dagger (cup A)) := by
  change dirac s A (convolution (𝟙 A) x) = _
  rw [dirac_product,id_tensorHom]

theorem haar_dagger (x : A ⟶ A) : haar s A (dagger x) = star (haar s A x) := by
  rw [haar_apply,haar_apply,← scalar_star]
  simp only [DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger,dagger_whiskerRight,assoc]

theorem haar_unit (A : C) [MonObj A] : haar s A (convolutionUnit A) = mass s A := by
  change dirac s A (convolution (convolutionUnit A) (𝟙 A)) = _
  rw [unit_convolution,dirac_unit]

variable (frob : IsBimoduleComultiplication (dagger μ[A]))
include frob

theorem plancherel_left (x y : A ⟶ A) :
    dirac s A (convolution x (reflect frob y)) = haar s A (dagger y ≫ x) := by
  rw [dirac_product,MonoidalCategory.tensorHom_def',assoc,← assoc,slide,
    haar_apply,comp_whiskerRight,assoc,assoc]

theorem plancherel_right (x y : A ⟶ A) :
    dirac s A (convolution (reflect frob x) y) = rightHaar s A (y ≫ dagger x) := by
  rw [dirac_product,MonoidalCategory.tensorHom_def',assoc,cap_slide,
    rightHaar_apply,whiskerLeft_comp,assoc]

theorem rightHaar_pos {x : A ⟶ A} (n : x ≠ 0) : 0 < rightHaar s A (x ≫ dagger x) := by
  let := pairing frob
  have e : cup A ≫ A ◁ x ≠ 0 := cup_ne_zero n
  have p := scalar_square s e
  rw [rightHaar_apply,whiskerLeft_comp,assoc]
  simpa only [DaggerCategory.dagger_comp,dagger_whiskerLeft,assoc] using p

end CatLib.QuantumSchur
