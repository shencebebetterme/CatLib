/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:53:03 +08:00
-/
import CatLib.FusionCategory.Grading.PicardCrossingTensor
import CatLib.FusionCategory.Grading.PicardSectorObstruction

/-! The sectors attached to an actual monoidal action carry its charge crossings. -/

open CategoryTheory MonoidalCategory CatLib CatLib.PicardModule CatLib.FusionCenter
open CatLib.BraidedAutEquivClass CatLib.BraidedAutEquivClass.LiftClasses
open scoped MonoidalLeftAction MonoidalRightAction
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {G : Type (u+1)} [Group G] {ρ : G →* BraidedAutEquivClass k C}
    {H : Type u} [Group H] (nd : IsMugerNondegenerate C) (ι : H →* G)
    (D : Discrete G ⥤ BraidedAut k C) [D.Monoidal]

local notation "Act" a => Functor.obj (BraidedAut.action D) (Discrete.mk a)
local notation "R" => reverseBraided (A := C)

example (d : ∀ g, BraidedAut.cls (D.obj (Discrete.mk g)) = ρ g) :
    letI := PicardModule.monoidal k C nd
    ∃ (F : Discrete G ⥤ PicardModule k C) (_ : F.Monoidal)
      (P : PicardMultiplication k H C) (_ : IsSectorMultiplication nd F ι P)
      (t : ∀ g : G, (Act g) ⋙ R ⋙ (F.obj (Discrete.mk g)).centralTransport ≅ R),
      (∀ g, (t g).hom.IsMonoidal) ∧
      ∀ (g : G) (X : C) (m : (F.obj (Discrete.mk g)).fusionBimodule.carrier),
        Nonempty (m ⊙ᵣ X ≅ (Act g).obj X ⊙ₗ m) := by
  let := PicardModule.monoidal k C nd
  let := boundaryMonoidal k C nd
  obtain ⟨P,p⟩ := exists_sectors nd ι (BraidedAut.liftClass d)
  obtain ⟨F,m,h,r⟩ := (hasSectors_iff nd ι d P).mp p
  obtain ⟨t,ht,_⟩ := exists_sectorCrossing.{u,u+1} nd F D h
  exact ⟨F,m,P,r,t,ht,fun g X y => ⟨((F.obj (Discrete.mk g)).boundaryCrossing (t g) X y).symm⟩⟩
