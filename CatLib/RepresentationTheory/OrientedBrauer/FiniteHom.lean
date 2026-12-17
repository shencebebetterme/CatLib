/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:00:30 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.MatchingBasis
public import CatLib.RepresentationTheory.OrientedBrauer.SignedDeligne

/-! # Finite-dimensional Hom spaces in the additive Karoubi envelope -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory Limits Idempotents AdditiveEnvelope
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {t : k} {σ : Option k}

/-- The completion used for each of the three presentations. -/
abbrev Completed (t : k) (σ : Option k) := Karoubi (Mat_ (Word t σ))

instance binarySums : HasBinaryBiproducts (Completed t σ) :=
  hasBinaryBiproducts_of_finite_biproducts _

instance finiteHom (X Y : Completed t σ) : FiniteDimensional k (X ⟶ Y) := by
  let : FiniteDimensional k (X.X ⟶ Y.X) :=
    inferInstanceAs (FiniteDimensional k (∀ i j, X.X.X i ⟶ Y.X.X j))
  let L : (X ⟶ Y) →ₗ[k] (X.X ⟶ Y.X) :=
    { toFun := fun f => f.f, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  exact FiniteDimensional.of_injective L (fun _ _ h => Karoubi.hom_ext _ _ h)

instance finiteEnd (X : Completed t σ) : FiniteDimensional k (End X) :=
  End.linearEquiv.symm.finiteDimensional

end CatLib.OrientedBrauer
