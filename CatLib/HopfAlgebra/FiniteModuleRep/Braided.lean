/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:20:57 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Dual
public import CatLib.HopfAlgebra.ModuleRep.Braided

/-! # Restricting the universal braiding to finite-dimensional modules -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [Ring H]

section Bialgebra
variable [Bialgebra k H]

/-- The full inclusion preserves tensor products and the unit with identity constraints. -/
instance toAllMonoidal : (toAll k H).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := fun f Y => ModuleRep.hom_ext (μ_natural_left (forget k H) f Y)
    μIso_hom_natural_right := fun X f => ModuleRep.hom_ext (μ_natural_right (forget k H) X f)
    associativity := fun X Y Z => ModuleRep.hom_ext (associativity (forget k H) X Y Z)
    left_unitality := fun X => ModuleRep.hom_ext (left_unitality (forget k H) X)
    right_unitality := fun X => ModuleRep.hom_ext (right_unitality (forget k H) X) }

end Bialgebra

variable [HopfAlgebra k H] (q : QuasitriangularStructure k H)

/-- The crossing is literally the crossing of the underlying arbitrary modules. -/
def braidingIso (X Y : FiniteModuleRep k H) : X ⊗ Y ≅ Y ⊗ X :=
  fullyFaithfulToAll.preimageIso (ModuleRep.braidingIso q X.asModuleRep Y.asModuleRep)

@[instance_reducible] def braidedCategory : BraidedCategory (FiniteModuleRep k H) := by
  let := ModuleRep.braidedCategory q
  let : (toAll k H).Faithful := fullyFaithfulToAll.faithful
  exact BraidedCategory.ofFaithful (toAll k H) (braidingIso q) fun X Y => by
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl

end CatLib.FiniteModuleRep
