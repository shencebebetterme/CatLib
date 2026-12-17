/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 07:30:59 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiniteModules
public import CatLib.TensorCategory.Module.RegularAlgebraModule
public import CatLib.FusionCategory.Center.DrinfeldIsomorphism
public import CatLib.CategoryTheory.Monoidal.Duality.DualExactness

/-! # The Frobenius pairing of a simple regular module

For a functional `t : A → 𝟙`, the map `A → Aᘁ` transposes the pairing
`(a,b) ↦ t(ab)`. Its kernel is a right ideal. If the regular module is
simple and `t ≠ 0`, this map is monic. For a commutative algebra in a
braided fusion category the pairing is then nondegenerate.
-/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A] [HasRightDual A]

/-- Transpose of `A ⊗ A → A → 𝟙`. In vector spaces it sends `a` to `b ↦ t(ab)`. -/
def toDual (t : A ⟶ 𝟙_ C) : A ⟶ Aᘁ :=
  tensorRightHomEquiv A A (Aᘁ) (𝟙_ C) (μ[A] ≫ t) ≫ (λ_ (Aᘁ : C)).hom

/-- Pairing the image of `a` against `b` recovers `t(ab)`. -/
@[reassoc] theorem toDual_evaluation (t : A ⟶ 𝟙_ C) :
    toDual t ▷ A ≫ ε_ A (Aᘁ) = μ[A] ≫ t := by
  apply (tensorRightHomEquiv A A (Aᘁ) (𝟙_ C)).injective
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation]
  simp [toDual]

section Radical
variable {V : Type*} [Category* V] [Abelian V] [MonoidalCategory V] [MonoidalPreadditive V]
  {B : V} [MonObj B] [HasRightDual B] [PreservesFiniteColimits (tensorRight B)]
  [Simple (RightModules.regular B)] {t : B ⟶ 𝟙_ V}

/-- If `B_B` is simple and `t ≠ 0`, the pairing `t ∘ μ` has zero left radical.
A map into its radical extends to a right ideal annihilated by `t`. -/
theorem mono_of_simple_regular (ht : t ≠ 0) : Mono (toDual t) := by
  apply Preadditive.mono_of_cancel_zero
  intro X g hg
  let T := rightModuleMonad B
  let R := RightModules.regular B
  let b : T.free.obj X ⟶ R := T.free.map g ≫ ⟨R.a, R.assoc.symm⟩
  have z : b.f ≫ t = 0 := by
    change (g ▷ B ≫ μ[B]) ≫ t = 0
    rw [Category.assoc, ← toDual_evaluation, ← comp_whiskerRight_assoc, hg]
    simp
  have zb : b = 0 := by
    by_contra nb
    let : Epi b := epi_of_nonzero_to_simple nb
    have : Epi b.f := T.forget.map_epi b
    exact ht ((cancel_epi b.f).mp (by simpa using z))
  have hb := congrArg Monad.Algebra.Hom.f zb
  change T.map g ≫ R.a = 0 at hb
  have w := T.η.naturality_assoc g R.a
  change g ≫ T.η.app R.A ≫ R.a = T.η.app X ≫ T.map g ≫ R.a at w
  rw [hb, comp_zero, show T.η.app R.A ≫ R.a = 𝟙 B from R.unit, Category.comp_id] at w
  exact w
end Radical

section Braided
variable {V : Type*} [Category* V] [MonoidalCategory V] [BraidedCategory V] [RightRigidCategory V]
  {B : V} [MonObj B] [IsCommMonObj B]

/-- For commutative `B`, the transpose of `t(ab)` agrees with its dual mate
after the Drinfeld isomorphism `B ≅ Bᘁᘁ`. -/
theorem drinfeld_mate (t : B ⟶ 𝟙_ V) :
    (drinfeldIso B).hom ≫ (toDual t)ᘁ = toDual t := by
  let f := toDual t
  apply (cancel_mono (λ_ (Bᘁ : V)).inv).mp
  rw [← tensorRightHomEquiv_whiskerRight_comp_evaluation, ← tensorRightHomEquiv_whiskerRight_comp_evaluation]
  apply congrArg
  change ((drinfeldIso B).hom ≫ fᘁ) ▷ B ≫ ε_ B (Bᘁ) = f ▷ B ≫ _
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, FusionCenter.drinfeldIso_evaluation,
    BraidedCategory.braiding_naturality_right_assoc, toDual_evaluation, ← Category.assoc, IsCommMonObj.mul_comm]
end Braided

section Fusion
variable {V : Type*} [Category* V] (k : Type*) [Field k] [FusionCategory k V]
  [BraidedCategory V] {B : V} [MonObj B] [IsCommMonObj B]
  [Simple (RightModules.regular B)] {t : B ⟶ 𝟙_ V}

/-- In a braided fusion category a nonzero functional on a commutative algebra
with simple regular module gives a perfect pairing `B ⊗ B → 𝟙`. -/
theorem isIso_of_simple_regular (ht : t ≠ 0) : IsIso (toDual t) := by
  let f := toDual t
  let : Mono f := mono_of_simple_regular ht
  let S := ShortComplex.cokernelSequence f
  have hs := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact f)
    (inferInstanceAs (Mono f)) (inferInstanceAs (Epi (cokernel.π f)))
  let : Epi (rightAdjointMate f) := (rightDual_shortExact k S hs).epi_g
  have : Epi f := by
    change Epi (toDual t)
    rw [← drinfeld_mate t]
    exact epi_comp _ (rightAdjointMate f)
  exact isIso_of_mono_of_epi f
end Fusion
end CatLib.FrobeniusPairing
