/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:45:32 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.GrothendieckFunctor
public import CatLib.CategoryTheory.ShortExactAdditive

/-! # Detecting virtual classes by a fully faithful functor

Every virtual class is a difference of two object classes. Thus if the target
Grothendieck ring distinguishes objects up to isomorphism, a fully faithful
exact monoidal functor induces an injection. For equivalences the quasi-inverse
gives the inverse ring map without any assumption on object classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.GrothendieckRing

open CategoryTheory Limits
open scoped ZeroObject

section Differences

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] [MonoidalCategory C]

theorem of_biprod (X Y : C) : of (X ⊞ Y) = of X + of Y :=
  of_shortExact _ (ShortComplex.shortExact_of_binaryBicone _ (BinaryBiproduct.isBilimit X Y))

/-- A virtual object can be represented by a single formal difference. -/
theorem exists_sub_of (a : GrothendieckRing C) : ∃ X Y : C, a = of X - of Y := by
  induction a using add_induction_on with
  | h_of X => exact ⟨X, 0, by rw [of_isZero (isZero_zero C), sub_zero]⟩
  | h_add _ _ hx hy =>
    obtain ⟨X, Y, rfl⟩ := hx
    obtain ⟨U, V, rfl⟩ := hy
    exact ⟨X ⊞ U, Y ⊞ V, by rw [of_biprod, of_biprod, sub_add_sub_comm]⟩
  | h_neg _ hx =>
    obtain ⟨X, Y, rfl⟩ := hx
    exact ⟨Y, X, neg_sub _ _⟩

/-- Full faithfulness reflects isomorphisms between the two terms of a
virtual class whose image vanishes. -/
theorem map_injective_of_full {D : Type*} [Category* D] [HasZeroMorphisms D]
    [MonoidalCategory D] (F : C ⥤ D) [F.Full] [F.Faithful] [F.Monoidal]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (h : ∀ X Y : D, of X = of Y → Nonempty (X ≅ Y)) :
    Function.Injective (map F) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  obtain ⟨X, Y, rfl⟩ := exists_sub_of a
  rw [map_sub, map_of, map_of, sub_eq_zero] at ha
  exact sub_eq_zero.mpr (of_iso (F.preimageIso (h _ _ ha).some))

end Differences

variable {C D : Type*} [Category* C] [HasZeroMorphisms C] [MonoidalCategory C]
  [Category* D] [HasZeroMorphisms D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence]

/-- A strong monoidal equivalence induces an isomorphism of Grothendieck rings. -/
def mapEquiv : GrothendieckRing C ≃+* GrothendieckRing D := by
  letI : F.asEquivalence.functor.Monoidal := inferInstanceAs F.Monoidal
  letI := F.asEquivalence.inverseMonoidal
  refine RingEquiv.ofRingHom (map F) (map F.asEquivalence.inverse)
    (ringHom_ext fun Y => ?_) (ringHom_ext fun X => ?_)
  · rw [RingHom.comp_apply, map_of, map_of, RingHom.id_apply]
    exact of_iso (F.asEquivalence.counitIso.app Y)
  · rw [RingHom.comp_apply, map_of, map_of, RingHom.id_apply]
    exact of_iso (F.asEquivalence.unitIso.symm.app X)

@[simp] theorem mapEquiv_apply (a : GrothendieckRing C) : mapEquiv F a = map F a := rfl

end CatLib.GrothendieckRing
