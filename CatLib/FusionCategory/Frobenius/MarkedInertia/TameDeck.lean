/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:00:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.RealizedLevels
public import CatLib.FusionCategory.Frobenius.QuasiRigid.TameLevels
public import CatLib.FusionCategory.Frobenius.DeckProjection

/-! # The tame image of the geometric deck group
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open ColoredBraid Sphere ColoredCoordinates
open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

variable {ι : Type*} {n : ℕ} {w : Fin n → ι} {l K : Type} [Field l] [Finite l] [Field K]
    [Algebra (AlgebraicClosure l) K] (M : Detectors.Frame (colorConstants w l) K)
    (Y : RootFrame (colorExtension w l))

local notation "𝕜" => AlgebraicClosure l

def tameDeck (p : ℕ) : group 𝕜 (M.x Y) (colorPerm w) →* (colorChart w l).tameGroup p :=
  ((colorChart w l).tameMap p).comp ((Detectors.geometric (colorChart w l)).comp (M.deck Y))

theorem tameDeck_surj (p : ℕ) [IsAlgClosed K] :
    Surjective (tameDeck M Y p) :=
  ((colorChart w l).tame_onto p).comp ((Detectors.surj _).comp (M.deck_onto Y))

theorem tameDeck_project (p : ℕ) (N : OpenNormalSubgroup ((colorChart w l).tameGroup p)) :
    (Images.project N).comp (tameDeck M Y p) =
      ((colorChart w l).tameFinite N).comp (M.deck Y) := rfl

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
