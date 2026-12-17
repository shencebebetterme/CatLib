/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:43:03 +08:00
-/
module

public import CatLib.TensorCategory.Module.ColumnFunctorsSemisimple
public import CatLib.TensorCategory.Module.BlockMoritaFaithful

/-! # Semisimplicity by descent to a diagonal fusion category

The dual of a single column is a fusion category. Evaluation at its simple
unit summand detects semisimplicity of the column functors. In characteristic
zero their module endofunctors are therefore projective.
-/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open RightExactModuleFunctor DualModuleCategory
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false

universe u v w
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [MultifusionCategory k C]
    {U : C} [Simple U] (u : Retract U (𝟙_ C))

/-- The reverse dual of a simple column is fusion even in positive characteristic. -/
@[instance_reducible] def columnDualFusion :
    FusionCategory k (DualModuleCategory C (Column u) k)ᴹᵒᵖ := by
  let := columnLinear k u
  let := diagonalTensor k u
  let := (diagonalTensor k u).rigid
  let := blockFusion k u
  let E := diagonalEquivalence k u
  let : E.symm.functor.Additive := Functor.additive_of_preserves_binary_products _
  let ss := isFiniteSemisimple_of_equivalence E.symm (IsMultifusionCategory.semisimple (k := k) (C := Block u u))
  let : Finite (SimpleClass (DualModuleCategory C (Column u) k)ᴹᵒᵖ) := FiniteAbelianCategory.finite_simples (k := k)
  let := IsMultifusionCategory.ofSemisimple k _ ss
  let : IsFusionCategory k (DualModuleCategory C (Column u) k)ᴹᵒᵖ := {}
  exact FusionCategory.ofExisting k _

variable [CharZero k] {M : Type w} [Category.{v} M] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]

local notation "D" => (DualModuleCategory C (Column u) k)ᴹᵒᵖ
local notation "R" => RightExactModuleFunctor C (Column u) M k

/-- After testing by the column, every module endofunctor is projective,
including when the original module category has several components. -/
theorem columnEnd_projective (ss : ∀ m : M, IsFiniteSemisimple m) :
    letI := columnLinear k u
    letI := columnFinite k u
    letI := RightExactModuleFunctor.abelian k C (Column u) M
    ∀ F : RightExactModuleFunctor D R R k, Projective F := by
  let := columnLinear k u
  let := columnFinite k u
  let := columnDualFusion k u
  let := (columnDualFusion k u).rigid
  let := RightExactModuleFunctor.abelian k C (Column u) M
  let := RightExactModuleFunctor.finiteAbelian k C (Column u) M
  have ex : IsExactModuleAction C M := fun _ _ _ => projective_of_semisimple ss _
  let := precompositionLinearModuleCategory k (columnExact k u) ex
  let d := DualModuleCategory.multifusion (C := D) k (columnFunctors_semisimple k u M ss)
  let := d
  let := d.rigid
  let E := (unmopEquiv (RightExactModuleFunctor D R R k)).symm
  intro F
  apply (E.map_projective_iff F).mp
  exact projective_of_semisimple (IsMultifusionCategory.semisimple (C := DualModuleCategory D R k) (k := k)) _


end CatLib.BlockMorita
