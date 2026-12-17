/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:12:07 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Composition
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! # Detecting scalar coupons by a split right trace

A section of the counit is a right cup with an endomorphism inserted.
Consequently the right trace takes some value to the identity. This proves
injectivity on a strand with scalar endomorphisms without semisimplicity of
any hom category.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Limits

variable {B : Type*} [Bicategory B] {A I : B} {f g : A ⟶ I}

namespace Ambi
variable (a : Ambi g)

/-- Bend a coupon into a cap on the target side. -/
def rightCapEquiv (f : A ⟶ I) : (f ⟶ g) ≃ (a.star ≫ f ⟶ 𝟙 I) :=
  (Iso.homCongr (Iso.refl _) (ρ_ g).symm).trans a.out.homEquiv₁

/-- Bend a coupon into a cup on the target side. -/
def rightCupEquiv (f : A ⟶ I) : (g ⟶ f) ≃ (𝟙 I ⟶ a.star ≫ f) :=
  (Iso.homCongr (ρ_ g).symm (Iso.refl _)).trans a.back.homEquiv₁.symm

theorem rightCapEquiv_apply (u : f ⟶ g) :
    a.rightCapEquiv f u = a.star ◁ u ≫ a.out.counit := by
  change a.out.homEquiv₁ (𝟙 f ≫ u ≫ (ρ_ g).inv) = _
  rw [Bicategory.Adjunction.homEquiv₁_apply]
  bicategory

theorem rightCupEquiv_apply (v : g ⟶ f) :
    a.rightCupEquiv f v = a.back.unit ≫ a.star ◁ v := by
  change a.back.homEquiv₁.symm ((ρ_ g).hom ≫ v ≫ 𝟙 f) = _
  rw [Bicategory.Adjunction.homEquiv₁_symm_apply]
  bicategory

/-- Composing these two bends computes the right trace. -/
theorem sew_right (u : f ⟶ g) (v : g ⟶ f) :
    a.rightCupEquiv f v ≫ a.rightCapEquiv f u = a.right (v ≫ u) := by
  rw [rightCupEquiv_apply, rightCapEquiv_apply, right, whiskerLeft_comp,
    Category.assoc, Category.assoc]

variable [∀ X Y : B, Preadditive (X ⟶ Y)] [LocallyAdditive B]

/-- A split cap yields a return coupon with right trace the identity. -/
theorem exists_right_return (u : f ⟶ g) (hu : u ≠ 0)
    (split : ∀ {w : I ⟶ I} (p : w ⟶ 𝟙 I), p ≠ 0 → ∃ s, s ≫ p = 𝟙 _) :
    ∃ v : g ⟶ f, a.right (v ≫ u) = 𝟙 (𝟙 I) := by
  have hz : a.rightCapEquiv f 0 = 0 := by
    rw [rightCapEquiv_apply, show a.star ◁ (0 : f ⟶ g) = 0 from
      (precomp I a.star).map_zero _ _, zero_comp]
  have hn : a.rightCapEquiv f u ≠ 0 :=
    fun h => hu ((a.rightCapEquiv f).injective (h.trans hz.symm))
  obtain ⟨s,hs⟩ := split _ hn
  exact ⟨(a.rightCupEquiv f).symm s, by rw [← a.sew_right, Equiv.apply_symm_apply, hs]⟩

end Ambi

variable {P : Planar B} (k : Type*) [Field k] [∀ X Y : B, Preadditive (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyLinear k B]

/-- At a nonzero strand with scalar endomorphisms, splitting nonzero maps
to the target identity suffices for injectivity of the right trace. -/
theorem Compatible.right_injective_of_split (_c : Compatible P) (f : A ⟶ I)
    (id : 𝟙 f ≠ 0) (scalar : ∀ t : f ⟶ f, ∃ r : k, t = r • 𝟙 f)
    (split : ∀ {w : I ⟶ I} (p : w ⟶ 𝟙 I), p ≠ 0 → ∃ s, s ≫ p = 𝟙 _) :
    Function.Injective (P.dual f).right := by
  have nz : (P.rightTrace k A I).tr f (𝟙 f) ≠ 0 := by
    obtain ⟨v,h⟩ := (P.dual f).exists_right_return _ id split
    change (P.rightTrace k A I).tr f (v ≫ 𝟙 f) = 𝟙 (𝟙 I) at h
    obtain ⟨r,hr⟩ := scalar v
    intro z
    rw [Category.comp_id, hr, map_smul, z, smul_zero] at h
    apply id
    have hz : f ◁ (0 : 𝟙 I ⟶ 𝟙 I) = 0 := (precomp I f).map_zero _ _
    rw [h, whiskerLeft_id] at hz
    simpa using congrArg (fun t => (ρ_ f).inv ≫ t ≫ (ρ_ f).hom) hz
  intro u v h
  change (P.rightTrace k A I).tr f u = (P.rightTrace k A I).tr f v at h
  obtain ⟨r,hr⟩ := scalar u
  obtain ⟨s,hs⟩ := scalar v
  rw [hr, hs, map_smul, map_smul] at h
  rw [hr, hs, (smul_left_injective k nz) h]

end CatLib.TwoCategory.StateSum
