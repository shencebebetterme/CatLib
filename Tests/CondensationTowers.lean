/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:19:03 +08:00
-/
import CatLib.FusionCategory.RelativeFree
import CatLib.Models.FiniteGroupRepresentations.CosetTransitivity
import CatLib.Models.FiniteGroupRepresentations.TannakianTower

/-! # Compatibility of direct and successive induction and descent -/

noncomputable section
open CatLib CategoryTheory CatLib.FiniteGroupRepresentations CatLib.LocalModules
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
universe u

variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    [NeZero (Nat.card G : k)] {H K : Subgroup G} (h : H ≤ K)

attribute [local instance] precomposeBraided subgroup_nonzero

example : (cosetCondensationIso k h).hom.IsMonoidal := inferInstance

example :
    (cosetCondensation k H).Isomorphic (cosetCondensationInStages k h) :=
  ⟨cosetCondensationIso k h,cosetCondensationIso_monoidal k h⟩

example :
    ∃ e : freeCoset k H ⋙ (cosetRelativeCondensation k h).equiv.functor ≅
      restrict k K ⋙ freeCoset k (H.subgroupOf K), e.hom.IsMonoidal := by
  obtain ⟨e,⟨m,_⟩,_⟩ := freeCosetRelative k h
  exact ⟨e,m⟩

section Transport

variable {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [BraidedCategory C] [FusionCategory k D] [BraidedCategory D]
    {A B : C} [MonObj A] [IsCommMonObj A] [MonObj B] [IsCommMonObj B]
    (ha : IsConnectedEtaleAlgebraObject k A) (hb : IsConnectedEtaleAlgebraObject k B)
    (u : A ⟶ B) [IsMonHom u] {Z : D} [MonObj Z] [IsCommMonObj Z]
    (E : LinearBraidedEquivalence k (LocalModules A) D)
    (i : E.equiv.functor.mapMon.obj (fromExtension u).toMon ≅ Mon.mk Z)

example (tr : ∀ X, Centralizes X A) (tr' : ∀ X, Centralizes X B) (tz : ∀ Y, Centralizes Y Z) :
    ∃ e : freeOn (𝟭 C) B tr' ⋙ (relativeCondensation ha u E hb i).equiv.functor ≅
      freeOn (𝟭 C) A tr ⋙ E.equiv.functor ⋙ freeOn (𝟭 D) Z tz, e.hom.IsMonoidal :=
  relativeCondensationFree ha hb u E i (𝟭 C) tr tr' tz

end Transport

section Tannakian

variable [CharZero k] {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C]

example (t : IsTannakian k C) {A B : C} [MonObj A] [IsCommMonObj A]
    [MonObj B] [IsCommMonObj B] (ha : IsConnectedEtaleAlgebraObject k A)
    (hb : IsConnectedEtaleAlgebraObject k B) (u : A ⟶ B) [IsMonHom u] :
    ∃ n : ℕ, fusionFPDim k B = fusionFPDim k A * n := by
  obtain ⟨G,_,_,_,tower⟩ := t.restriction_tower
  obtain ⟨K,_,_,_,next⟩ := tower A ha
  obtain ⟨H,_,size,_⟩ := next B hb u inferInstance
  exact ⟨H.index,size⟩

end Tannakian
