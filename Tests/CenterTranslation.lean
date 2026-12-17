/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:50:37 +08:00
-/
import CatLib.FusionCategory.Morita.CenterTranslation

/-! # The ENO center comparison on an arbitrary invertible bimodule -/

noncomputable section
open CategoryTheory MonoidalCategory MonoidalOpposite CatLib
open scoped MonoidalLeftAction MonoidalRightAction

section
variable {C : Type*} [Category* C] [MonoidalCategory C]

example : (CenterOpposite.functor C).IsEquivalence := inferInstance

example : letI := reverseBraiding (Center C)
          (CenterOpposite.functor C).Braided := CenterOpposite.braided

example (X Y : Center C) :
    (Functor.LaxMonoidal.μ (CenterOpposite.functor C) X Y).f.unmop = (X.2.β Y.1).inv :=
  CenterOpposite.μ_unmop X Y

example (Z : Center C) (m : C) :
    (CentralTranslationComparison.regular C).iso Z m = Z.2.β m := rfl
end

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D} (h : M.HasInverse)

example (Z : Center C) (m : M.carrier) :
    Z.1 ⊙ₗ m ≅ m ⊙ᵣ (h.centerEquivalence.equiv.functor.obj Z).1 :=
  h.translationIso Z m

example (F : LinearBraidedEquivalence k (Center C) (Center D)) :
    h.centerEquivalence.Isomorphic F ↔
      Nonempty (CentralTranslationComparison M.carrier
        (F.equiv.functor ⋙ CenterOpposite.functor D)) :=
  h.isomorphic_iff_translation F.equiv.functor

#print axioms CenterOpposite.braided
#print axioms CenterOpposite.μ_unmop
#print axioms CentralTranslationComparison.regular
#print axioms FiniteSemisimpleBimoduleCategory.HasInverse.centerEquivalence_transport
#print axioms FiniteSemisimpleBimoduleCategory.HasInverse.isomorphic_iff_translation
#print axioms FiniteSemisimpleBimoduleCategory.HasInverse.translationIso
