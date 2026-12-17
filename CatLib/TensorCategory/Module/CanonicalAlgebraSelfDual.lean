/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:54:03 +08:00
-/
module

public import CatLib.TensorCategory.Module.CanonicalAlgebraComponents
public import CatLib.TensorCategory.Module.FrobeniusPairing
public import CatLib.TensorCategory.Module.HopfBimoduleObject

/-! # Self-duality of the canonical algebra over a fusion category

A nonzero functional on an algebra with simple right regular module gives
a monomorphism into the dual. Their Frobenius–Perron dimensions agree,
so this already gives a Frobenius algebra in the absence of a braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.CanonicalAlgebra

open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false


open FrobeniusPairing FiniteTensorCategory Limits MonObj
attribute [local instance 2000] RightRigidCategory.rightDual

section Algebra
variable (k : Type*) [Field k] [IsAlgClosed k] {E : Type*} [Category* E]
  [FiniteTensorCategory k E] (A : E) [MonObj A] [Simple (RightModules.regular A)]

/-- Every nonzero functional on a simple right regular module realizes
the dual regular module as the regular one. -/
def regularIsoOfFunctional (t : A ⟶ 𝟙_ E) (ht : t ≠ 0) :
    RightModules.dualRegular A ≅ RightModules.regular A := by
  let := ModObj.regular A
  let f := toDual t
  let : Mono f := mono_of_simple_regular ht
  let : IsIso f := isIso_of_mono_of_fpDim_eq k f (fpDim_rightDual k A).symm
  refine (Monad.Algebra.isoMk (A := RightModules.regular A) (B := RightModules.dualRegular A)
    (asIso f) ?_).symm
  change f ▷ A ≫ RightModules.rightDualAction A A = μ[A] ≫ f
  have ext {X : E} {u v : X ⟶ Aᘁ} (eq : u ▷ A ≫ ε_ A (Aᘁ) = v ▷ A ≫ ε_ A (Aᘁ)) : u = v := by
    apply (cancel_mono (λ_ (Aᘁ : E)).inv).mp
    simpa only [tensorRightHomEquiv_whiskerRight_comp_evaluation] using
      congrArg (tensorRightHomEquiv X A (Aᘁ) (𝟙_ E)) eq
  apply ext
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, RightModules.rightDualAction_eval,
    associator_naturality_left_assoc, ← whisker_exchange_assoc]
  change _ ≫ A ◁ μ[A] ≫ f ▷ A ≫ ε_ A (Aᘁ) = μ[A] ▷ A ≫ f ▷ A ≫ ε_ A (Aᘁ)
  rw [toDual_evaluation, MonObj.mul_assoc_assoc]

end Algebra

universe u v w
variable (k : Type*) [Field k] [IsAlgClosed k] {E : Type u} {M : Type w}
  [Category.{v} E] [FusionCategory k E] [Category.{v} M] [Abelian M] [Linear k M]
  [MonoidalLeftAction E M] [LinearModuleCategory E M k] {m : M} [Simple m]
  {H : M → E} (h : ∀ n, ModuleInternalHom E m n (H n))
  (ss : ∀ n : M, IsFiniteSemisimple n)
  (gen : ∀ n : M, ∃ (X : E) (v : X ⊙ₗ m ⟶ n), Epi v)

/-- The internal end of a simple generator of a semisimple module category
has a right-regular self-duality. In particular this applies to the regular
enveloping action and the tensor unit. -/
def regularSelfDual :
    RightModules.dualRegular (endAlgebra (h m)).X ≅ RightModules.regular (endAlgebra (h m)).X := by
  let ex : IsExactModuleAction E M := fun P _ n => projective_of_semisimple ss (P ⊙ₗ n)
  let := preservesFiniteColimits_of_exactAction h ex
  let : (ModuleInternalHom.comparison h).IsEquivalence := (reconstructionOfGenerator h gen).isEquivalence
  let := simple_obj (ModuleInternalHom.comparison h) m
  let : Simple (RightModules.regular (endAlgebra (h m)).X) := Simple.of_iso (comparisonGeneratorIso h).symm
  let := FusionCategory.simpleUnit (C := E) k
  let : (actionRight E m).Additive := Functor.additive_of_preserves_binary_products _
  have hu : identity (h m) ≠ 0 := by
    intro hz
    have eq := identity_eval (h m)
    rw [hz, show (0 : 𝟙_ E ⟶ H m) ⊵ₗ m = 0 from (actionRight E m).map_zero _ _,
      zero_comp] at eq
    exact id_nonzero m (by rw [← (λₗ[E] m).inv_hom_id, ← eq, comp_zero])
  let := mono_of_nonzero_from_simple hu
  let := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) (𝟙_ E)
  let := injective_of_projective (𝟙_ E)
  let t : H m ⟶ 𝟙_ E := Injective.factorThru (𝟙 _) (identity (h m))
  refine regularIsoOfFunctional k (endAlgebra (h m)).X t (fun eq => id_nonzero (𝟙_ E) ?_)
  rw [← Injective.comp_factorThru (𝟙 (𝟙_ E)) (identity (h m))]
  change identity (h m) ≫ t = 0
  rw [eq, comp_zero]

end CatLib.CanonicalAlgebra
