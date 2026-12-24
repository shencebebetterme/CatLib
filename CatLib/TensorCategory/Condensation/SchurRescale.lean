/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:52:28 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurCanonical
public import CatLib.FusionRing.Analysis.Convolution

/-! # Changing the normalization of a dagger Frobenius algebra

Multiply the multiplication by a nonzero scalar and the algebra unit
by its inverse. The Frobenius laws survive and the convolution changes
by the squared modulus. Its canonical normalization is unchanged.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj CStarCategory
open MonoidalLinear UnitaryMonoidalCategory
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C]

@[instance_reducible] def rescale (A : C) [MonObj A] (r : ℂ) (p : r ≠ 0) : MonObj A where
  one := r⁻¹ • η[A]
  mul := r • μ[A]
  one_mul := by
    rw [smul_whiskerRight,Linear.smul_comp,Linear.comp_smul,inv_smul_smul₀ p,MonObj.one_mul]
  mul_one := by
    rw [whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul,inv_smul_smul₀ p,MonObj.mul_one]
  mul_assoc := by
    simp only [smul_whiskerRight,whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul,MonObj.mul_assoc]

variable [CStarCategory C] {A : C} [MonObj A] (r : ℂ) (p : r ≠ 0)
    (s : ScalarUnit C)

theorem rescale_frobenius (f : IsBimoduleComultiplication (dagger μ[A])) :
    letI := rescale A r p
    IsBimoduleComultiplication (dagger μ[A]) := by
  change (r • μ[A]) ≫ dagger (r • μ[A]) =
    A ◁ dagger (r • μ[A]) ≫ (α_ A A A).inv ≫ (r • μ[A]) ▷ A ∧
    (r • μ[A]) ≫ dagger (r • μ[A]) =
    dagger (r • μ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (r • μ[A])
  simp only [dagger_smul,whiskerLeft_smul,smul_whiskerRight,Linear.smul_comp,Linear.comp_smul]
  constructor
  · rw [smul_comm,f.1]
  rw [smul_comm,f.2]

theorem rescale_mass (u : η[A] ≫ dagger η[A] = 𝟙 (𝟙_ C)) :
    letI := rescale A r p
    mass s A = (star r * r)⁻¹ := by
  change scalar s ((r⁻¹ • η[A]) ≫ dagger (r⁻¹ • η[A])) = _
  rw [dagger_smul,Linear.smul_comp,Linear.comp_smul,u,smul_smul,scalar_id,star_inv₀,
    mul_inv_rev]

omit [CStarCategory C] in
theorem rescale_nonzero (n : η[A] ≠ 0) :
    letI := rescale A r p
    η[A] ≠ 0 := smul_ne_zero (inv_ne_zero p) n

theorem rescale_convolution (x y : A ⟶ A) :
    (letI := rescale A r p; convolution x y) = (star r * r) • convolution x y := by
  change dagger (r • μ[A]) ≫ (x ⊗ₘ y) ≫ (r • μ[A]) = _
  rw [dagger_smul,Linear.smul_comp,Linear.comp_smul,Linear.comp_smul,smul_smul,convolution]

variable [UnitaryMonoidalCategory C] {I : Type*} [Fintype I] (E : Coordinates I A)
  (f : IsBimoduleComultiplication (dagger μ[A])) (n : η[A] ≠ 0)

theorem Coordinates.canonical_convolution (x y : I → ℂ) :
    (E.pair s f n).canonical.convolution x y =
      mass s A • E.eval.symm (convolution (E.eval x) (E.eval y)) := by
  apply (E.pair s f n).canonical.fourier.injective
  rw [FusionBialgebra.fourier_convolution,E.canonical_fourier,E.canonical_fourier,
    E.canonical_fourier,map_smul,LinearEquiv.apply_symm_apply,map_smul,smul_mul_assoc,
    mul_smul_comm,fourier_mul]

theorem rescale_canonical (u : η[A] ≫ dagger η[A] = 𝟙 (𝟙_ C)) (x y : I → ℂ) :
    (let g := rescale_frobenius r p f
     let a := rescale_nonzero r p n
     letI := rescale A r p
     (E.pair s g a).canonical.convolution x y) =
       E.eval.symm (convolution (E.eval x) (E.eval y)) := by
  dsimp only
  have m := rescale_mass r p s u
  have c := rescale_convolution r p (E.eval x) (E.eval y)
  let := rescale A r p
  rw [E.canonical_convolution,m,c,
    map_smul,inv_smul_smul₀ (mul_ne_zero (star_ne_zero.mpr p) p)]

include E in
theorem rescale_canonical_iff (u : η[A] ≫ dagger η[A] = 𝟙 (𝟙_ C)) :
    (let g := rescale_frobenius r p f
     letI := rescale A r p
     IsCanonical s g) ↔ star r * r = 1 := by
  have m := rescale_mass r p s u
  have g := rescale_frobenius r p f
  let : FiniteDimensional ℂ (A ⟶ A) :=
    Module.Finite.of_surjective E.eval.toLinearMap E.eval.surjective
  let := rescale A r p
  change IsCanonical s g ↔ _
  have i := scalar_id s 1
  rw [one_smul] at i
  rw [canonical_iff s g E.commuting,← (scalar s).injective.eq_iff,i,← mass,m,inv_eq_one]

end CatLib.QuantumSchur
