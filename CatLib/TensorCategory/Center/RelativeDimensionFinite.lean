/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:58:35 +08:00
-/
module

public import CatLib.TensorCategory.Center.RelativeDimensionAbelian

/-!
# Finiteness of a relative Drinfeld center

Induction sends an injective cogenerator of the ambient category to an
injective cogenerator of the relative center. This needs only the adjunction,
independently of the construction of its right adjoint.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeCenter

open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [MonoidalCategory C]
    [Category* D] [FiniteTensorCategory k D] (F : C ⥤ D) [F.Monoidal]
    [RigidCategory (RelativeCenter F)] {I : D ⥤ RelativeCenter F}

/-- With right adjoint to the forgetful functor, the rigid relative center is finite. -/
theorem finiteAbelianOfAdjunction (adj : forget F ⊣ I) :
    FiniteAbelianCategory k (RelativeCenter F) := by
  obtain ⟨J, inj, cog⟩ := FiniteAbelianCategory.exists_injective_coseparator (C := D) k
  let := adj.map_injective J inj
  exact FiniteAbelianCategory.ofInjectiveCoseparator k (I.obj J) (cog.rightAdjoint_obj adj)

/-- Finiteness with the original linear and monoidal structures. -/
@[instance_reducible] def finiteTensorOfAdjunction (adj : forget F ⊣ I) :
    FiniteTensorCategory k (RelativeCenter F) := by
  let : IsMultitensorCategory k (RelativeCenter F) := { }
  let := finiteAbelianOfAdjunction k F adj
  let : IsTensorCategory k (RelativeCenter F) := {
    unit_scalars := scalarEnd k _ (IsTensorCategory.unit_scalars (k := k) (C := D)) }
  exact { }

end CatLib.RelativeCenter
