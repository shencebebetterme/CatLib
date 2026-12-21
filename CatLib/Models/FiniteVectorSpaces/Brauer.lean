/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:53:03 +08:00
-/
module

public import CatLib.Models.FiniteVectorSpaces.Fusion
public import CatLib.FusionCategory.Grading.GeneratorIndex

/-! # The reducible target in Burciu, Theorem 3.9

In finite-dimensional vector spaces the unit has trivial character
kernel. Two copies of it do not embed in any one of its tensor powers.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib

attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- A sum of two copies of a simple cannot embed in a simple. -/
theorem no_mono_double_simple {C : Type*} [Category* C] [Abelian C] (X Y : C)
    [Simple X] [Simple Y] (f : X ⊞ X ⟶ Y) : ¬ Mono f := by
  intro hf
  let i : X ⟶ X ⊞ X := biprod.inl
  have nz : i ≫ f ≠ 0 := fun h => Simple.not_isZero X (IsZero.of_mono_eq_zero _ h)
  let := isIso_of_mono_of_nonzero nz
  let := epi_of_epi i f
  let := isIso_of_mono_of_epi f
  have : Epi i := by
    rw [show i = (i ≫ f) ≫ inv f by simp]
    infer_instance
  have z : (biprod.snd : X ⊞ X ⟶ X) = 0 := zero_of_epi_comp i biprod.inl_snd
  exact Simple.not_isZero X (IsZero.of_epi_eq_zero _ z)

namespace FiniteVectorSpaces
universe u
variable (k : Type u) [Field k] [IsAlgClosed k]

local instance : Finite (SimpleClass (FGModuleCat.{u} k)) :=
  FiniteAbelianCategory.finite_simples (k := k)

theorem brauer_counterexample :
    let := Fintype.ofFinite (SimpleClass (FGModuleCat.{u} k))
    (∀ i j : SimpleClass (FGModuleCat.{u} k), fusionClassBasis k i * fusionClassBasis k j =
      fusionClassBasis k j * fusionClassBasis k i) ∧
    HasTrivialCharacterKernel k (𝟙_ (FGModuleCat.{u} k)) ∧
    ∀ n : ℕ, ∀ f : (𝟙_ (FGModuleCat.{u} k)) ⊞ (𝟙_ (FGModuleCat.{u} k)) ⟶ tensorPowerObject (𝟙_ (FGModuleCat.{u} k)) n, ¬ Mono f := by
  let := Fintype.ofFinite (SimpleClass (FGModuleCat.{u} k))
  refine ⟨fun i j => ?_,IsTensorGenerator.trivialKernel k ?_,fun n => ?_⟩
  · rw [(simpleClass_eq_line k i).trans (simpleClass_eq_line k j).symm]
  · apply (isTensorGenerator_iff_powerGenerates k _).mpr
    intro i
    refine ⟨0,(tensorPower_coeff_iff k _ i 0).mpr ?_⟩
    obtain ⟨e⟩ := line_iso_simple k i.rep
    exact ⟨e.inv,fun h => Simple.not_isZero i.rep (IsZero.of_mono_eq_zero _ h)⟩
  · let : Simple (𝟙_ (FGModuleCat.{u} k)) := simple_line k
    have : Simple (tensorPowerObject (𝟙_ (FGModuleCat.{u} k)) n) := by
      induction n with
      | zero => exact simple_line k
      | succ n ih => exact Simple.of_iso (λ_ _)
    exact no_mono_double_simple _ _

end FiniteVectorSpaces
end CatLib
