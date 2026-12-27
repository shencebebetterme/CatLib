/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:46:00 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.RelativeProduct
public import CatLib.FusionCategory.ModularExtension.Relative.Group

/-! # The relative product action on fermionic extensions

On a marked super Witt model, the translation defined using the Ising class
agrees with the relative product action for its chosen Müger center marking.
For super vector spaces this identifies the additive and multiplicative
operations on the same set of minimal extension classes.
-/

@[expose] public section
namespace CatLib.Fermionic.Extension
open TensorCategory MinimalExtension

/-- Translation by the Ising index of a class computes the relative product
with that class along the specified copy of super vector spaces. -/
theorem glue_eq_productEquiv {B : SuperWitt.Model ℂ} (x : Classes B)
    (g : Classes (SuperWitt.sVec ℂ)) :
    letI := AdmitsFusion.ofExisting ℂ B.C
    glue x g = productEquiv B.base x g := by
  let := AdmitsFusion.ofExisting ℂ B.C
  refine Quotient.inductionOn₂ x g ?_
  intro M N
  obtain ⟨Z, h⟩ := exists_relativeProduct M N
  exact ((glue_eq_iff M N Z).mpr h).trans
    (productEquiv_cls (s := B.base) (X := M) (G := N) (Y := Z) h).symm

/-- Addition transported from the Witt kernel is the relative product
multiplication of minimal extensions of super vector spaces. -/
theorem add_eq_mul (x g : Classes (SuperWitt.sVec ℂ)) : x + g = x * g :=
  (glue_eq_add x g).symm.trans ((glue_eq_productEquiv x g).trans (productEquiv_id x g))

end CatLib.Fermionic.Extension
