/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:53:16 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.QSystem
public import CatLib.CategoryTheory.Dagger.Polar.Root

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
  obtain ⟨a,ha⟩ := hx.tensor hy
  let := dagger_mul_mono A
  apply Preadditive.mono_of_cancel_zero
  intro X f hf
  have z : (f ≫ dagger μ[A] ≫ a) ≫ dagger (f ≫ dagger μ[A] ≫ a) = 0 := by
    have h := congrArg (· ≫ dagger f) hf
    simp only [convolution,ha,assoc,Limits.zero_comp] at h
    simpa only [assoc,DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger] using h
  have e := (comp_dagger_eq_zero_iff _).mp z
  apply (cancel_mono (dagger μ[A] ≫ (x ⊗ₘ y))).mp
  rw [Limits.zero_comp,ha,← assoc (dagger μ[A]),← assoc,e,Limits.zero_comp]

theorem convolution_iso [FiniteDimensional ℂ (A ⟶ A)]
    {x y : A ⟶ A} (hx : Positive x) (hy : Positive y) [IsIso x] [IsIso y] :
    IsIso (convolution x y) := by
  let := convolution_mono hx hy
  let a := convolution x y
  let T := Linear.rightComp ℂ A a
  have inj : Function.Injective T := fun _ _ h => (cancel_mono a).mp h
  obtain ⟨b,h⟩ := (LinearMap.injective_iff_surjective.mp inj) (𝟙 A)
  change b ≫ a = 𝟙 A at h
  exact ⟨b,(cancel_mono a).mp (by rw [assoc,h,comp_id,id_comp]),h⟩

end QuantumSchur
end CatLib
