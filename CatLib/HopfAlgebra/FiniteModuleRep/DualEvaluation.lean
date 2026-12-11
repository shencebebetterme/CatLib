module

public import CatLib.HopfAlgebra.FiniteModuleRep.Dual

/-! # Evaluation of mates on finite-dimensional Hopf modules -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- The transpose defining the mate is ordinary precomposition of linear functionals. -/
theorem rightAdjointMate_apply {X Y : FiniteModuleRep k H} (f : X ⟶ Y)
    (φ : Module.Dual k Y.V) (x : X.V) :
    (show Module.Dual k X.V from (rightAdjointMate f).hom.hom φ) x = φ (f.hom.hom x) := by
  have e := congrArg (fun t => t.hom.hom (φ ⊗ₜ[k] x)) (rightAdjointMate_comp_evaluation f)
  exact e

end CatLib.FiniteModuleRep
