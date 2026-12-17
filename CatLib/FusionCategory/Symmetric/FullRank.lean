/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:03:38 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.DeligneGeneral
public import CatLib.CategoryTheory.Monoidal.AlternatingSummand
public import CatLib.CategoryTheory.Monoidal.LinearDescent

/-! # Free modules of full rank after arbitrary scalar extension

In EGNO 9.10.10 only X must belong to the positive fusion category.
The algebra can live in any symmetric additive enlargement. In
particular its underlying object need not have finite length. All
modules are local by symmetry, and the relative tensor is additive
by descent along the quotient maps.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsPositiveSymmetricOver
open CategoryTheory MonoidalCategory Limits FusionCenter AlternatingPower
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C]
  (pos : IsPositiveSymmetricOver k C)
  {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
  [Preadditive D] [MonoidalPreadditive D]

include pos

/-- Any additive braided tensor functor preserves the exterior-power bound. -/
theorem alt_map_eq_zero (F : C ⥤ D) [F.Braided] [F.Additive] {X : C} {d : ℕ}
    (dim : symmetricDimension k X = d) : alt (F.obj X) (d+1) = 0 := by
  have van := pos.antisymmetrizer_eq_zero X dim (Nat.lt_succ_self d)
  have nz : (((d+1).factorial : k)⁻¹) ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (d+1).factorial_ne_zero)
  have h : alt X (d+1) = 0 := (smul_eq_zero.mp van).resolve_left nz
  apply (cancel_mono (comparison F X (d+1)).hom).mp
  rw [functor_natural, h, F.map_zero, comp_zero, zero_comp]

/-- EGNO 9.10.10 for an arbitrary additive braided change of scalars. -/
theorem isZero_after_extension [HasFiniteBiproducts D] [HasBinaryBiproducts D]
    (F : C ⥤ D) [F.Braided] [F.Additive] {X : C} {d : ℕ}
    (dim : symmetricDimension k X = d) {N : D} (split : F.obj X ≅
      (⨁ fun _ : Fin d => 𝟙_ D) ⊞ N) : IsZero N :=
  isZero_complement split (pos.alt_map_eq_zero F dim)

variable [HasCoequalizers D]
  [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- In an enlargement J of the original category take the actual free
module functor for a commutative algebra A. Neither rigidity of the
enlargement nor separability or finiteness of A is assumed. -/
theorem isZero_free_complement_in (J : C ⥤ D) [J.Braided] [J.Additive]
    (A : D) [MonObj A] [IsCommMonObj A] [HasFiniteBiproducts (LocalModules A)]
    [HasBinaryBiproducts (LocalModules A)]
    {X : C} {d : ℕ} (dim : symmetricDimension k X = d) {N : LocalModules A}
    (split : (LocalModules.symmetricFree A).obj (J.obj X) ≅
      (⨁ fun _ : Fin d => 𝟙_ (LocalModules A)) ⊞ N) : IsZero N := by
  let (M N : LocalModules A) : Epi (Functor.LaxMonoidal.μ (LocalModules.forget A) M N) := by
    rw [LocalModules.forget_tensorator]; infer_instance
  let := monoidalPreadditiveOfEpiTensorators (LocalModules.forget A)
  let : (LocalModules.symmetricFree A).Additive := ⟨by
    intro U V f g
    apply ObjectProperty.hom_ext
    apply Monad.Algebra.Hom.ext
    change (f + g) ▷ A = f ▷ A + g ▷ A
    simp⟩
  exact pos.isZero_after_extension (J ⋙ LocalModules.symmetricFree A) dim split

end CatLib.IsPositiveSymmetricOver
