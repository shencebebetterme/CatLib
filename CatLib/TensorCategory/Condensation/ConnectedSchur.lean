/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:54:11 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurProduct
public import CatLib.TensorCategory.Module.CanonicalDimensionInterpolation

/-! # The nonvanishing part of the quantum Schur theorem

For a connected dagger Frobenius algebra, multiplication cannot
annihilate a tensor of two nonzero endomorphisms. Contracting one
factor with its adjoint and the Frobenius cup gives a nonzero vector
from the unit, so connectedness forces the other factor to vanish
if the product vanishes. No specialness normalization is used.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj CStarCategory Limits
open UnitaryMonoidalCategory MonoidalPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C]

theorem cup_ne_zero {A : C} [ExactPairing A A] {f : A ⟶ A} (hf : f ≠ 0) :
    η_ A A ≫ A ◁ f ≠ 0 := by
  intro h
  let e := tensorLeftHomEquiv (𝟙_ C) A A A
  have t : e ((ρ_ A).hom ≫ f) = η_ A A ≫ A ◁ f := by
    change (λ_ (𝟙_ C)).inv ≫ η_ A A ▷ (𝟙_ C) ≫ (α_ A A (𝟙_ C)).hom ≫
        A ◁ ((ρ_ A).hom ≫ f) = _
    rw [whiskerLeft_comp]
    monoidal
  have z : e 0 = 0 := by
    change (λ_ (𝟙_ C)).inv ≫ η_ A A ▷ (𝟙_ C) ≫ (α_ A A (𝟙_ C)).hom ≫
        A ◁ (0 : A ⊗ 𝟙_ C ⟶ A) = _
    simp
  apply hf
  apply (cancel_epi (ρ_ A).hom).mp
  rw [comp_zero]
  exact e.injective (t.trans (h.trans z.symm))

variable {A : C} [MonObj A]

theorem contract_zero {a b : A ⟶ A} (h : (a ⊗ₘ b) ≫ μ[A] = 0)
    (u : 𝟙_ C ⟶ A ⊗ A) :
    ((u ≫ A ◁ a ≫ μ[A]) ⊗ₘ b) ≫ μ[A] = 0 := by
  calc
    _ = u ▷ A ≫ ((𝟙 A ⊗ₘ a) ⊗ₘ b) ≫ μ[A] ▷ A ≫ μ[A] := by
      rw [← tensorHom_id,← tensorHom_id,tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc,id_tensorHom,id_comp,comp_id,assoc]
    _ = _ := by
      rw [MonObj.mul_assoc,associator_naturality_assoc,id_tensorHom,
        ← whiskerLeft_comp_assoc,h]
      simp

variable [Linear ℂ C] [CStarCategory C] [UnitaryMonoidalCategory C]
    (frob : IsBimoduleComultiplication (dagger μ[A]))
include frob

theorem contraction_ne_zero {a : A ⟶ A} (ha : a ≠ 0) :
    η[A] ≫ dagger μ[A] ≫ A ◁ dagger a ≫ A ◁ a ≫ μ[A] ≠ 0 := by
  let := daggerComonObj A
  let := CanonicalAlgebra.frobeniusPairing (A := A) frob
  let u := (η[A] ≫ dagger μ[A]) ≫ A ◁ dagger a
  have nu : u ≠ 0 := cup_ne_zero (A := A) (f := dagger a)
    (fun e => ha (by simpa using congrArg dagger e))
  intro z
  apply nu
  apply (comp_dagger_eq_zero_iff _).mp
  have t := congrArg (· ≫ dagger η[A]) z
  simpa only [u,DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger,dagger_whiskerLeft,
    assoc,zero_comp] using t

variable [MonoidalLinear ℂ C] (connected : Module.finrank ℂ (𝟙_ C ⟶ A) = 1)
include connected

theorem product_ne_zero {a b : A ⟶ A} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a ⊗ₘ b) ≫ μ[A] ≠ 0 := by
  intro h
  let u := (η[A] ≫ dagger μ[A]) ≫ A ◁ dagger a
  have n : u ≫ A ◁ a ≫ μ[A] ≠ 0 := by
    simpa only [u,assoc] using contraction_ne_zero frob ha
  obtain ⟨c,e⟩ := (finrank_eq_one_iff_of_nonzero' _ n).mp connected η[A]
  have t : (η[A] ⊗ₘ b) ≫ μ[A] = 0 := by
    rw [← e,MonoidalCategory.tensorHom_def,MonoidalLinear.smul_whiskerRight,Linear.smul_comp,
      Linear.smul_comp,← MonoidalCategory.tensorHom_def,contract_zero h u,smul_zero]
  rw [MonoidalCategory.tensorHom_def',assoc,MonObj.one_mul,leftUnitor_naturality] at t
  exact hb ((cancel_epi (λ_ A).hom).mp (by rw [t,comp_zero]))

/-- On a connected dagger Frobenius algebra, the convolution of
nonzero positive operators is nonzero. -/
theorem convolution_ne_zero {x y : A ⟶ A} (hx : Positive x) (hy : Positive y)
    (nx : x ≠ 0) (ny : y ≠ 0) : convolution x y ≠ 0 := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  intro h
  rw [convolution_square,comp_dagger_eq_zero_iff] at h
  apply product_ne_zero frob connected (a := dagger a) (b := dagger b)
    (fun e => nx (by rw [e,comp_zero])) (fun e => ny (by rw [e,comp_zero]))
  simpa only [DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger,tensor_dagger,
    dagger_zero] using congrArg dagger h

end CatLib.QuantumSchur
