/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:10:18 +08:00
-/
module

public import CatLib.FusionCategory.AlgebraModuleDual
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# Higher Ext of bimodules over separable algebras (EGNO 9.1.2)

Present (A,B)-bimodules as left A-objects in right B-modules. Applying
semisimplicity twice makes every bimodule projective. Taking A = B and
the regular bimodule gives the vanishing in the alternative proof.
-/

@[expose] public section
namespace CatLib.Bimodule
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type*) [Field k] {C : Type*} [Category* C] [MultifusionCategory k C]
    (A B : Mon C)
local notation "M" => RightModules B.X
local notation "D" => LeftActionModules (M) A.X

/-- Separability on both sides is sufficient, even for different algebras. -/
theorem semisimple_of_separable (a : IsSeparableAlgebraObject A.X)
    (b : IsSeparableAlgebraObject B.X) :
    letI : PreservesFiniteColimits (actionLeft (M) A.X) := (actionLeft_exact A.X).2
    ∀ X : (D), IsFiniteSemisimple X := by
  let : PreservesFiniteColimits (actionLeft (M) A.X) := (actionLeft_exact A.X).2
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k B.X
  have ss := RightModules.semisimple B.X k (IsMultifusionCategory.semisimple (k := k)) b
  exact LeftActionModules.semisimple (M) A.X k a ss

/-- Positive Ext groups vanish for arbitrary coefficients. -/
theorem ext_subsingleton_of_separable (a : IsSeparableAlgebraObject A.X)
    (b : IsSeparableAlgebraObject B.X) :
    letI : PreservesFiniteColimits (actionLeft (M) A.X) := (actionLeft_exact A.X).2
    ∀ [HasExt.{w} (D)] (X Y : (D)) (n : ℕ), Subsingleton (Abelian.Ext.{w} X Y (n + 1)) := by
  let : PreservesFiniteColimits (actionLeft (M) A.X) := (actionLeft_exact A.X).2
  intro _ X Y n
  let := projective_of_semisimple (semisimple_of_separable k A B a b) X
  exact Abelian.Ext.subsingleton_of_projective X Y n

end CatLib.Bimodule
