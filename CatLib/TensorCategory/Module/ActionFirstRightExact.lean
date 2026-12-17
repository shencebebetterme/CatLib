/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:28:11 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionFirstExact

/-! # From right exactness to exactness for a rigid action

The converse direction to the argument in EGNO 7.3.3. A monomorphism
of acting objects has an epimorphic right dual. Precomposition with its
action detects equality, by the adjunction of 7.1.6. Thus the right
exact action constructed by the Deligne universal property is exact.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M]
    [MonoidalLeftAction C M] (k : Type*) [Field k] [Abelian C] [MonoidalPreadditive C]
    [Linear k C] [MultiringCategory k C] [RightRigidCategory C]
    [∀ n : M, PreservesFiniteColimits (actionRight C n)]
include k

/-- A right exact orbit functor for every module object implies preservation
of monomorphisms by every orbit functor. -/
theorem actionRight_preservesMonomorphisms (m : M) :
    (actionRight C m).PreservesMonomorphisms := by
  constructor
  intro X Y f hf
  let S := ShortComplex.cokernelSequence f
  have hs := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact f)
    hf (inferInstanceAs (Epi (cokernel.π f)))
  have : Epi (rightAdjointMate f) := (rightDual_shortExact k S hs).epi_g
  constructor
  intro n g h eq
  have : Epi ((fᘁ) ⊵ₗ n) := (actionRight C n).map_epi (rightAdjointMate f)
  obtain ⟨a,rfl⟩ := ((actionDualAdjunction M X (Xᘁ)).homEquiv n m).surjective g
  obtain ⟨b,rfl⟩ := ((actionDualAdjunction M X (Xᘁ)).homEquiv n m).surjective h
  apply congrArg ((actionDualAdjunction M X (Xᘁ)).homEquiv n m)
  apply (cancel_epi ((fᘁ) ⊵ₗ n)).mp
  apply ((actionDualAdjunction M Y (Yᘁ)).homEquiv n m).injective
  rw [actionDualAdjunction_naturality, actionDualAdjunction_naturality]
  exact eq

attribute [local instance] Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts

/-- Right exactness in the first variable of a rigid action suffices. -/
theorem actionRight_preservesFiniteLimits [Abelian M] (m : M) :
    PreservesFiniteLimits (actionRight C m) := by
  have := actionRight_preservesMonomorphisms (C := C) k m
  have : (actionRight C m).Additive := Functor.additive_of_preservesBinaryBiproducts _
  have := Functor.preservesHomology_of_preservesMonos_and_cokernels (actionRight C m)
  exact Functor.preservesFiniteLimits_of_preservesHomology _

end CatLib
