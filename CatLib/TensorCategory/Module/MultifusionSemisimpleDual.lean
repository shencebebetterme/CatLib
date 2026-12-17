/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:51:02 +08:00
-/
module

public import CatLib.TensorCategory.Module.ColumnTestFunctor
public import CatLib.TensorCategory.Module.ColumnDescent
public import CatLib.TensorCategory.Module.ColumnMoritaSemisimple

/-! # Semisimplicity of the dual over a multifusion category

A simple module endofunctor is detected on at least one column. On that
column Morita postcomposition has projective values, so an epimorphism
onto the simple splits after testing. Descent recovers the section on the
original category. This works separately for each simple, without a
connectedness assumption on the acting category.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open RightExactModuleFunctor BlockMorita
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false

private theorem balancedAbelian (A : Type*) [Category* A] [Abelian A] : CategoryTheory.Balanced A := inferInstance

universe u v w
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [MultifusionCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] (ss : ∀ m : M, IsFiniteSemisimple m)

include ss

local notation "R" => RightExactModuleFunctor C M M k

/-- Every epimorphism onto a simple module endofunctor splits. -/
theorem splitEpi_to_simple_of_multifusion {F G : R} [Simple F] (f : G ⟶ F) [Epi f] :
    IsSplitEpi f := by
  obtain ⟨U,s,u,m,visible⟩ := exists_visible_column k F
  let := columnLinear k u
  let := columnFinite k u
  let := RightExactModuleFunctor.abelian k C (Column u) M
  have ex : IsExactModuleAction C M := fun _ _ _ => projective_of_semisimple ss _
  let B := columnOrbit k u m
  let d := rightAdjointData B ex
  let K := moritaHom k (Column u) ex ex
  let : Epi (K.map f) := moritaHom_map_epi k (Column u) ex f
  let := columnEnd_projective k u ss (K.obj F)
  let split : IsSplitEpi (K.map f) := IsSplitEpi.mk'
    ⟨Projective.factorThru (𝟙 _) (K.map f), Projective.factorThru_comp _ _⟩
  exact splitEpi_of_column k (Column u) ex d.2 ss f ⟨columnUnit k u,visible⟩ split

/-- Module endofunctors of any finite semisimple module category over a
multifusion category are semisimple in characteristic zero. -/
theorem endofunctors_semisimple_of_multifusion :
    letI := RightExactModuleFunctor.abelian k C M M
    ∀ F : R, IsFiniteSemisimple F := by
  let := RightExactModuleFunctor.abelian k C M M
  let := RightExactModuleFunctor.finiteAbelian k C M M
  let := balancedAbelian R
  intro F
  apply semisimple_of_split_sequences _ (LocallyFinite.finite_length (k := k) F)
  intro S hs _
  let := hs.epi_g
  let := splitEpi_to_simple_of_multifusion k ss S.g
  exact ⟨ShortComplex.Splitting.ofExactOfSection S hs.exact (section_ S.g) (IsSplitEpi.id _) hs.mono_f⟩

end CatLib.DualModuleCategory
