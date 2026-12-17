/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:57:36 +08:00
-/
module

public import CatLib.TensorCategory.Module.DoubleDualFull
public import CatLib.TensorCategory.Module.DualLinearAction
public import CatLib.TensorCategory.Module.ExactModuleConverse
public import CatLib.TensorCategory.Module.Indecomposable

/-! # Indecomposability over the dual category (EGNO 7.12.13)

If the orbit functor of `X` is faithful, the counit at the tensor unit gives
an epimorphism `H(X) ⟶ 𝟙` for its left adjoint `H`. Hence each `Y` is a
quotient of the value at `X` of the rank-one module functor `H(-) ⊙ Y`.
For a simple tensor unit this applies to every nonzero `X`.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u v w

section
variable (k : Type*) [Field k] {C M : Type*}
    [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [FiniteAbelianCategory k C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] (X Y : M)

/-- A faithful orbit presents every object by a rank-one translate of its base point. -/
theorem exists_rankOne_epi [(actionRight C X).Faithful] :
    ∃ f : rankOne (orbitLeftAdjoint (C := C) k X) Y ⊙ₗ X ⟶ Y, Epi f := by
  let H := (orbitLeftAdjoint (C := C) k X).obj.toFunctor
  let p : H.obj X ⟶ 𝟙_ C := H.map (λₗ[C] X).inv ≫ orbitCounit k X (𝟙_ C)
  have : Epi p := epi_comp (H.map (λₗ[C] X).inv) (orbitCounit k X (𝟙_ C))
  exact ⟨(actionRight C Y).map p ≫ (λₗ[C] Y).hom, epi_comp ((actionRight C Y).map p) _⟩

/-- Every nonzero object generates under the dual action and taking quotients. -/
theorem exists_translate_epi_of_nonzero [Simple (𝟙_ C)] (hx : ¬ IsZero X) :
    ∃ (F : DualModuleCategory C M k) (f : F ⊙ₗ X ⟶ Y), Epi f := by
  let : (actionRight C X).Additive := Functor.additive_of_preserves_binary_products _
  let : (actionRight C X).Faithful := faithful_of_detects_zero (actionRight C X)
    (actionRight_detects_zero (C := C) X hx)
  exact ⟨rankOne (orbitLeftAdjoint (C := C) k X) Y, exists_rankOne_epi (C := C) k X Y⟩

end

/-- EGNO 7.12.13. A finite exact module category over a finite tensor category
is indecomposable over its dual. The field may be arbitrary. -/
theorem indecomposable (k : Type*) [Field k]
    {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] (exactM : IsExactModuleAction C M) :
    letI := finiteMultitensorOfExact k exactM
    IsIndecomposableModuleCategory k (DualModuleCategory C M k) M := by
  let := finiteMultitensorOfExact k exactM
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  apply indecomposable_of_translate_hom
  intro X Y hx hy
  obtain ⟨F, f, ef⟩ := exists_translate_epi_of_nonzero (C := C) k X Y hx
  exact ⟨F, f, fun eq => hy (IsZero.of_epi_eq_zero f eq)⟩

end CatLib.DualModuleCategory
