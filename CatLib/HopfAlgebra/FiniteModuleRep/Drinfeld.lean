/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:21:34 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Braided
public import CatLib.HopfAlgebra.ModuleRep.AntipodeDual
public import CatLib.FusionCategory.Center.DrinfeldIsomorphism

/-! # The action of the Drinfeld element on a module

Pairing the categorical Drinfeld morphism with a functional is evaluation
after the crossing. On a pure summand a ⊗ b of R this pairs the functional
with S(b)a acting on the vector.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory MonoidalCategory TensorProduct QuasitriangularStructure TwistedBy HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (q : QuasitriangularStructure k H)
    (X : FiniteModuleRep k H)

/-- EGNO 8.9.5(ii), as an equality of functionals on the usual dual. -/
theorem drinfeldIso_apply (x : X.V) :
    letI := braidedCategory q
    (show Module.Dual k (Module.Dual k X.V) from (CatLib.drinfeldIso X).hom.hom.hom x) =
      Module.evalEquiv k X.V (X.ρ q.drinfeldUnit.val x) := by
  let := braidedCategory q
  ext φ
  have h := FusionCenter.drinfeldIso_evaluation X
  have e := congrArg (fun f => f.hom.hom (x ⊗ₜ[k] φ)) h
  exact e.trans (ModuleRep.crossed_dualEvaluation (X := X.asModuleRep) q x φ)

end CatLib.FiniteModuleRep
