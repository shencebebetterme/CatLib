/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:53:16 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.QSystem
public import CatLib.CategoryTheory.Dagger.Polar.Compression
public import CatLib.CategoryTheory.Linear.FiniteEnd

/-! # Schur products for dagger algebra objects

The factorization in Liu, Palcoux and Wu, Theorem 7.1, proves
positivity for arbitrary positive inputs. We also treat invertible
positive inputs. This result requires only the unit axiom for the
algebra and finite dimensionality of its endomorphism space.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category MonoidalCategory MonObj CStarCategory
open UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
    [MonoidalCategory C] [UnitaryMonoidalCategory C]

theorem CStarCategory.Positive.tensor {A B : C} {x : A ⟶ A} {y : B ⟶ B}
    (hx : Positive x) (hy : Positive y) : Positive (x ⊗ₘ y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a ⊗ₘ b,by rw [tensor_dagger,tensorHom_comp_tensorHom]⟩

namespace QuantumSchur
variable {A : C} [MonObj A]

def convolution (x y : A ⟶ A) : A ⟶ A := dagger μ[A] ≫ (x ⊗ₘ y) ≫ μ[A]

theorem convolution_square (a b : A ⟶ A) :
    convolution (a ≫ dagger a) (b ≫ dagger b) =
      (dagger μ[A] ≫ (a ⊗ₘ b)) ≫ dagger (dagger μ[A] ≫ (a ⊗ₘ b)) := by
  rw [convolution,DaggerCategory.dagger_comp,tensor_dagger,DaggerCategory.dagger_dagger,
    assoc,← assoc (a ⊗ₘ b),tensorHom_comp_tensorHom]

/-- Conjugation by an algebra map is multiplicative for convolution.
No compatibility between the dagger and multiplication is assumed. -/
theorem convolution_push {B : C} [MonObj B] (f : A ⟶ B) [IsMonHom f]
    (x y : A ⟶ A) :
    convolution (dagger f ≫ x ≫ f) (dagger f ≫ y ≫ f) =
      dagger f ≫ convolution x y ≫ f := by
  rw [convolution,convolution,← tensorHom_comp_tensorHom,← tensorHom_comp_tensorHom,
    assoc,assoc,← IsMonHom.mul_hom,← tensor_dagger,← assoc,← DaggerCategory.dagger_comp,
    ← IsMonHom.mul_hom,DaggerCategory.dagger_comp]
  simp only [assoc]

theorem positive {x y : A ⟶ A} (hx : Positive x) (hy : Positive y) :
    Positive (convolution x y) := by
  simpa only [convolution,DaggerCategory.dagger_dagger] using (hx.tensor hy).sandwich (dagger μ[A])

theorem dagger_mul_mono (A : C) [MonObj A] : Mono (dagger μ[A]) := by
  have h := congrArg dagger (MonObj.one_mul A)
  rw [DaggerCategory.dagger_comp,show dagger (λ_ A).hom = _ from leftUnitor_unitary A] at h
  let : Mono (dagger μ[A] ≫ dagger (η[A] ▷ A)) := h.symm ▸ inferInstanceAs (Mono (λ_ A).inv)
  exact mono_of_mono _ (dagger (η[A] ▷ A))

theorem convolution_mono {x y : A ⟶ A} (hx : Positive x) (hy : Positive y)
    [IsIso x] [IsIso y] : Mono (convolution x y) := by
  let := dagger_mul_mono A
  simpa only [convolution,DaggerCategory.dagger_dagger] using
    (hx.tensor hy).mono_sandwich (dagger μ[A])

theorem convolution_iso [FiniteDimensional ℂ (A ⟶ A)]
    {x y : A ⟶ A} (hx : Positive x) (hy : Positive y) [IsIso x] [IsIso y] :
    IsIso (convolution x y) := by
  let := convolution_mono hx hy
  exact isIso_of_mono_end ℂ _

end QuantumSchur
end CatLib
