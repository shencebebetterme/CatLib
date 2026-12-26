/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.Unitarise.SemisimpleCStarBridge.
-/
module
public import CatLib.FusionCategory.Unitarity.Lifting.SemisimpleCStarBridge
public import CatLib.FusionCategory.Unitarity.Lifting.SemisimpleCStarSchur.Properties
public import CatLib.FusionCategory.Unitarity.Linear.CStarTensor.Properties

@[expose] public section
open CatLib
/-! # Semisimple C*-categories in the toolkit -/

universe v u

open CategoryTheory

namespace CatLib.TensorCategory

open DaggerCategory

variable (D : Type u) [Category.{v} D] [Preadditive D] [Linear ℂ D] [DaggerCategory D] [DaggerLinear D]

/-- A semisimple C*-category is locally finite abelian. -/
theorem IsSemisimpleCStarCategory.isLocallyFinite [IsSemisimpleCStarCategory D] :
    AdmitsLocallyFinite ℂ D :=
  have := IsSemisimpleCStarCategory.hasFiniteBiproducts (C := D)
  isLocallyFinite_of_scalar_biproducts
    (fun _ _ f h => IsProperDagger.eq_zero_of_dagger_comp_self f h)
    IsSemisimpleCStarCategory.exists_simples_biproduct

/-- A semisimple C*-category is semisimple. -/
theorem IsSemisimpleCStarCategory.isSemisimple [IsSemisimpleCStarCategory D] : HasSimpleBiproducts D :=
  isSemisimple_of_scalar_biproducts
    (fun _ _ f h => IsProperDagger.eq_zero_of_dagger_comp_self f h)
    IsSemisimpleCStarCategory.exists_simples_biproduct

end CatLib.TensorCategory
