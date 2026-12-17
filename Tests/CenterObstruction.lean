/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:06:32 +08:00
-/
import CatLib.FusionCategory.Morita.CenterObstruction

/-! # Checking the center obstruction directly from bimodule classes -/

noncomputable section
open CategoryTheory CatLib CatLib.InvertibleBimoduleClass CatLib.BraidedAutEquivClass

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {G : Type (u+1)} [Group G]
    (M : G → InvertibleBimoduleRepresentative.{u+1,u} k C C)
    (p : ∀ g h, Nonempty (BimoduleTensorProduct.{u,u+1} k C C C
      (M g).val.carrier (M h).val.carrier (M (g*h)).val.carrier))

example (g : G) : (isMultiplicative_of M p).centerHom g⁻¹ =
    BraidedAutEquivClass.of (M g).property.centerEquivalence :=
  (isMultiplicative_of M p).centerHom_inv_eq g (M g) rfl

example : groupCohomology
    (twistedCoefficients (invertibleCoefficients (isMultiplicative_of M p).centerHom)) 3 :=
  (isMultiplicative_of M p).obstruction₃

example (h : (isMultiplicative_of M p).obstruction₃ = 0) :
    ∃ ρ : G →* BraidedAutEquivClass k (Center C), ∃ L : Lift ρ, ∀ g,
      Nonempty (CentralTranslationComparison (M g).val.carrier
        ((L.representatives.T g⁻¹).equiv.functor ⋙ CenterOpposite.functor C)) := by
  obtain ⟨ρ,L,w⟩ := (isMultiplicative_of M p).obstruction₃_eq_zero_iff.mp h
  exact ⟨ρ,L,fun g => w g (M g) rfl⟩

example : (regular_multiplicative (k := k) (C := C) (G := G)).obstruction₃ = 0 :=
  obstruction₃_regular

#print axioms InvertibleBimoduleClass.IsMultiplicative.centerHom_eq_iff
#print axioms InvertibleBimoduleClass.IsMultiplicative.obstruction₃_eq_zero_iff
#print axioms InvertibleBimoduleClass.IsMultiplicative.liftTorsor
#print axioms InvertibleBimoduleClass.obstruction₃_regular
