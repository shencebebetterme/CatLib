/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:26:57 +08:00
-/
module

public import CatLib.TensorCategory.Module.TranslationFaithfulness
public import CatLib.FusionCategory.Morita.InvertibleClasses

/-!
# Full faithfulness of translations on invertible bimodules

For inverse bimodule categories `M,N`, the relative product `N ⊠_C M ≃ D`
turns each module transformation `R_X ⟶ R_Y` on `M` into one on the
regular module `D`. The latter is right translation by a unique map
`f : X ⟶ Y`. A slice of the opposite product containing `𝟙_ C` as a
retract gives a faithful test on `M`, so the original transformation
was already translation by `f`.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
Proposition 4.2.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalRightAction Limits
open Functor.LaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe u

namespace InverseBimoduleCategories
variable {k : Type u} [Field k] {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D C}
    (p : InverseBimoduleCategories.{u,u+1} k C D M.carrier N.carrier)

/-- The inverse pairing admits a faithful slice `n ⊠ − : M ⥤ D`. -/
theorem exists_faithful_second :
    ∃ n, (p.right.tensor.obj.second n).Faithful := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  obtain ⟨m,n,⟨r⟩⟩ := p.left.toRelativeDeligneTensorProduct.exists_retract_simple_of_semisimple
    (IsMultifusionCategory.semisimple (k := k)) (𝟙_ C)
  let := p.left.outer.rightLinear m
  exact ⟨n, p.right.toRelativeDeligneTensorProduct.faithful_second_of_retract
    M.leftAt M.leftBy (p.left.tensor.obj.second m) (p.left.tensor.property.2 m) n r⟩

include p in
/-- Both inverse pairings imply that `D → Fun_C(M,M)`, `X ↦ (− · X)` is fully faithful.
This holds in arbitrary characteristic. -/
def fullyFaithful_rightTranslations : M.bimodule.rightTranslations.FullyFaithful := by
  let := p.right.faithful_rightTranslations
  let := p.right.full_rightTranslations _ (Classical.choose_spec p.exists_faithful_second)
  exact Functor.FullyFaithful.ofFullyFaithful _

end InverseBimoduleCategories
end CatLib
