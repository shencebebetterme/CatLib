/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:11:20 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurRotation

/-! # The involution of the convolution algebra

Take the right transpose of the dagger with respect to the Frobenius
self-duality. This is conjugate-linear and involutive. It preserves
ordinary composition and reverses convolution.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj MonoidalLinear MonoidalPreadditive
open CStarCategory UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C : Type*} [Category* C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [CStarCategory C] [UnitaryMonoidalCategory C]
  {A : C} [MonObj A]

def cup (A : C) [MonObj A] : 𝟙_ C ⟶ A ⊗ A := η[A] ≫ dagger μ[A]

omit [UnitaryMonoidalCategory C] in
theorem cup_dagger (A : C) [MonObj A] : dagger (cup A) = μ[A] ≫ dagger η[A] := by simp [cup]

variable (frob : IsBimoduleComultiplication (dagger μ[A]))

@[instance_reducible] def pairing (frob : IsBimoduleComultiplication (dagger μ[A])) :
    ExactPairing A A :=
  let := daggerComonObj A
  CanonicalAlgebra.frobeniusPairing frob

@[instance_reducible] def selfDual (frob : IsBimoduleComultiplication (dagger μ[A])) :
    HasRightDual A := @HasRightDual.mk _ _ _ _ A (pairing frob)

def reflect (frob : IsBimoduleComultiplication (dagger μ[A])) (x : A ⟶ A) : A ⟶ A :=
  @rightAdjointMate C _ _ A A (selfDual frob) (selfDual frob) (dagger x)

include frob
theorem cup_ext {x y : A ⟶ A} (h : cup A ≫ A ◁ x = cup A ≫ A ◁ y) : x = y := by
  let := pairing frob
  change η_ A A ≫ A ◁ x = η_ A A ≫ A ◁ y at h
  apply (cancel_epi (ρ_ A).hom).mp
  rw [← tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft (Y := A),
    ← tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft (Y := A),h]

theorem slide (x : A ⟶ A) : cup A ≫ A ◁ reflect frob x = cup A ≫ dagger x ▷ A :=
  @coevaluation_comp_rightAdjointMate _ _ _ A A (selfDual frob) (selfDual frob) (dagger x)

theorem cap_slide (x : A ⟶ A) :
    reflect frob x ▷ A ≫ dagger (cup A) = A ◁ dagger x ≫ dagger (cup A) := by
  rw [cup_dagger]
  exact @rightAdjointMate_comp_evaluation _ _ _ A A (selfDual frob) (selfDual frob) (dagger x)

theorem reflect_reflect (x : A ⟶ A) : reflect frob (reflect frob x) = x := by
  apply cup_ext frob
  rw [slide]
  simpa using congrArg dagger (cap_slide frob x)

theorem reflect_comp (x y : A ⟶ A) :
    reflect frob (x ≫ y) = reflect frob x ≫ reflect frob y := by
  apply cup_ext frob
  rw [slide,DaggerCategory.dagger_comp,comp_whiskerRight,whiskerLeft_comp,
    ← assoc,← assoc,slide,assoc (cup A) (dagger x ▷ A),← whisker_exchange,← assoc,slide]

theorem reflect_convolution (x y : A ⟶ A) :
    reflect frob (convolution x y) = convolution (reflect frob y) (reflect frob x) := by
  let := daggerComonObj A
  apply cup_ext frob
  rw [slide,dagger_convolution]
  exact rotate_product (A := A) (show IsFrobeniusAlgebraObject A from frob)
    (slide frob x).symm (slide frob y).symm

variable [MonoidalPreadditive C]
theorem reflect_add (x y : A ⟶ A) : reflect frob (x+y) = reflect frob x + reflect frob y := by
  apply cup_ext frob
  rw [slide,dagger_add,add_whiskerRight,whiskerLeft_add,
    Preadditive.comp_add,Preadditive.comp_add,slide,slide]

theorem reflect_smul [MonoidalLinear ℂ C] (r : ℂ) (x : A ⟶ A) :
    reflect frob (r • x) = star r • reflect frob x := by
  apply cup_ext frob
  rw [slide,dagger_smul,smul_whiskerRight,whiskerLeft_smul,
    Linear.comp_smul,Linear.comp_smul,slide]

end CatLib.QuantumSchur
