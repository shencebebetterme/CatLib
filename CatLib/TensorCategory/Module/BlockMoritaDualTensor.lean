/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:07:55 +08:00
-/
module

public import CatLib.TensorCategory.Module.BlockMoritaIndecomposable
public import CatLib.TensorCategory.Module.DualProjectors
public import CatLib.TensorCategory.Module.PrecompositionExact

/-! # Finite tensor structure of the diagonal blocks

Reversing tensor order does not change the endomorphisms of the unit.
Apply this observation to the dual of each indecomposable column in
EGNO 7.17.5. The unit summand itself ensures the column is nonzero.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k]

/-- The reverse of a finite tensor category has the same scalars at the unit. -/
@[instance_reducible] def FiniteTensorCategory.reverseTensor (C : Type*) [Category* C]
    [FiniteTensorCategory k C] : FiniteTensorCategory k Cᴹᵒᵖ := by
  let d := FiniteMultitensorCategory.reverseTensor k C
  letI := d.toMultitensorCategory.toIsMultitensorCategory
  let scalar := IsTensorCategory.unit_scalars (C := C) (k := k)
  refine { toFiniteMultitensorCategory := d, toIsTensorCategory := { unit_scalars := ?_ } }
  constructor
  · intro r s eq
    exact scalar.injective (End.ext (congrArg (fun f : End (𝟙_ Cᴹᵒᵖ) => f.asHom.unmop) eq))
  · intro f
    obtain ⟨r, hr⟩ := scalar.surjective (End.of f.asHom.unmop)
    exact ⟨r, End.ext (Quiver.Hom.unmop_inj (congrArg End.asHom hr))⟩

universe u v w
variable [IsAlgClosed k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]

/-- In diagrammatic composition order the endofunctors of a nonzero
indecomposable exact module category also form a finite tensor category. -/
@[instance_reducible] def DualModuleCategory.reverseFiniteTensorOfIndecomposable
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M] [Nonempty (SimpleClass M)]
    (ex : IsExactModuleAction C M) (hi : IsIndecomposableModuleCategory k C M) :
    FiniteTensorCategory k (DualModuleCategory C M k)ᴹᵒᵖ := by
  let := finiteTensorOfExact k ex hi
  exact FiniteTensorCategory.reverseTensor k (DualModuleCategory C M k)

namespace BlockMorita
variable {U : C} [Simple U] (i : Retract U (𝟙_ C))

omit [IsAlgClosed k] in
/-- The supporting simple summand is simple in its own column. -/
theorem columnUnit_simple : Simple (columnUnit k i) := by
  let : Simple ((column i).ι.obj (columnUnit k i)) := inferInstanceAs (Simple U)
  exact (column i).ι.simple_of_simple_obj _

/-- The reversed dual of the column of a simple unit summand, with
the canonical composition tensor product and its scalar tensor unit. -/
@[instance_reducible] def diagonalTensor :
    FiniteTensorCategory k (DualModuleCategory C (Column i) k)ᴹᵒᵖ := by
  let := columnLinear k i
  let := columnFinite k i
  let := columnUnit_simple k i
  let : Nonempty (SimpleClass (Column i)) := ⟨SimpleClass.of (columnUnit k i)⟩
  exact DualModuleCategory.reverseFiniteTensorOfIndecomposable k
    (columnExact k i) (column_indecomposable k i)

end BlockMorita
end CatLib
