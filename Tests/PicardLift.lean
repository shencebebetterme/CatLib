/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:33:52 +08:00
-/
import CatLib.FusionCategory.Grading.PicardSector
import CatLib.FusionCategory.Morita.PicardTwist

/-! Picard realizations, tensorators and normalized relative products. -/

open CategoryTheory MonoidalCategory CatLib CatLib.PicardModule CatLib.BraidedAutEquivClass
open Functor.LaxMonoidal
universe u z
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (max z u)} [Category.{u} C] [BraidedFusionCategory k C]
    {G : Type (max z u)} [Group G] (ρ : G →* BraidedAutEquivClass k C)
    (nd : IsMugerNondegenerate C)

example :
    letI := PicardModule.monoidal k C nd
    (∃ (F : Discrete G ⥤ PicardModule k C) (_ : F.Monoidal),
      ∀ g, PicardClasses.nondegenerateBoundaryIso k C nd (F.obj (Discrete.mk g)).cls = ρ g) ↔
    ∃ (F : Discrete G ⥤ BraidedAut k C) (_ : F.Monoidal),
      ∀ g, BraidedAut.cls (F.obj (Discrete.mk g)) = ρ g :=
  (PicardModule.exists_monoidalLift_iff.{u,z} ρ nd).trans
    (BraidedAut.exists_monoidalLift_iff.{z,u} ρ nd).symm

variable {ρ} (L : Lift ρ) {F : Discrete G ⥤ PicardModule k C}
    [@Functor.Monoidal _ _ _ _ _ (PicardModule.monoidal k C nd) F]
    (h : ∀ g, PicardClasses.nondegenerateBoundaryIso k C nd (F.obj (Discrete.mk g)).cls = ρ g)

example (x : groupCohomology (twistedCoefficients (invertibleCoefficients ρ)) 2)
    (e : letI := Lift.invertibleTorsor.{z,u} nd L
         x +ᵥ liftClass nd h = liftClass nd h) :
    letI := PicardModule.monoidal k C nd
    ∃ (j : G → G → (Skeleton C)ˣ) (i : F ≅ F), ∀ a b : G,
      (μ F (Discrete.mk a) (Discrete.mk b) ≫
        ((F.obj (Discrete.mk (a*b))).autEquiv.symm (j a b)).asIso.hom) ≫
        i.hom.app (Discrete.mk (a*b)) =
        (i.hom.app (Discrete.mk a) ⊗ₘ i.hom.app (Discrete.mk b)) ≫
          μ F (Discrete.mk a) (Discrete.mk b) := by
  obtain ⟨j,_,_,i,t⟩ := (vadd_liftClass_iff.{u,z} nd L h h x).mp e
  exact ⟨j,i,t⟩

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {H : Type u} [Group H] (ρ : ULift.{u+1} H →* BraidedAutEquivClass k C)
    (nd : IsMugerNondegenerate C)

example (h : invertibleObstruction₃.{u+1,u} ρ nd = 0) :
    ∃ (F : Discrete (ULift.{u+1} H) ⥤ PicardModule k C) (P : PicardMultiplication k H C),
      (∀ g, PicardClasses.nondegenerateBoundaryIso k C nd
        (F.obj (Discrete.mk (ULift.up g))).cls = ρ (ULift.up g)) ∧
      ∀ g, Nonempty (BimoduleCategoryEquivalence C C (P.piece g).carrier
        (F.obj (Discrete.mk (ULift.up g))).fusionBimodule.carrier) := by
  let := PicardModule.monoidal k C nd
  obtain ⟨F,_,p⟩ := (exists_monoidalLift_iff.{u,u+1} ρ nd).mpr h
  obtain ⟨P,J,_⟩ := exists_sectorMultiplication nd F (MulEquiv.ulift.symm.toMonoidHom)
  exact ⟨F,P,fun g => p (ULift.up g),fun g => ⟨J g⟩⟩
