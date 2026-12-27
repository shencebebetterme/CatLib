/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:05:19 +08:00
-/
import CatLib.FusionCategory.Morita.TranslationChange

open CategoryTheory CatLib CatLib.CentralTranslationComparison

universe u z
variable {k : Type u} [Field k] {C D : Type z} [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D]
    {M N : FiniteSemisimpleBimoduleCategory.{z,u} k C D}
    [M.rightActionDual.IsEquivalence] [N.rightActionDual.IsEquivalence]
    {F G : Center C ⥤ Center D} [F.Monoidal] [G.Monoidal]
    (e : CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor D))
    (d : CentralTranslationComparison N.carrier (G ⋙ CenterOpposite.functor D))
    (J : BimoduleCategoryEquivalence C D M.carrier N.carrier)

example : e.changeIso d J ≪≫ d.changeIso e J.symm = Iso.refl F := by
  rw [← e.changeIso_trans d e J J.symm,
    e.changeIso_of_iso e (J.trans J.symm) (BimoduleCategoryEquivalence.refl C D M.carrier)
      J.unitIso.symm, e.changeIso_refl]

#print axioms existsUnique_changeIso
#print axioms changeIso_symm
