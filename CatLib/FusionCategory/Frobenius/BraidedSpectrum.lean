/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:05:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidFunctor
public import CatLib.FusionCategory.Frobenius.Braided
public import CatLib.FusionCategory.Frobenius.Proposition41
public import CatLib.TensorCategory.Braided.Twist

/-! # The braid spectrum of an arbitrary braided fusion category

For Corollary 4.5 of Burciu–Palcoux–Shen, transfer the spectrum through
the braided sphericalization and its modular center. A spectral scalar is
detected by failure of invertibility of the shifted braid. This works even
when the forgetful functor does not give all morphisms between lifts.
-/

public section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits ArtinBraid FusionCenter BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace DiskMap
variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C]
    [FusionCategory ℂ D] [BraidedCategory C] [BraidedCategory D]
    {X S : C} {n : ℕ} {b : GroupOn n} {z : ℂ}
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The source of a nonzero eigenvector need not be simple. -/
theorem integral_of_eigenmap (h : MonochromaticBraidSpectrum ℂ C)
    (u : S ⟶ word X n) (hu : u ≠ 0) (he : u ≫ move X b = z • u) : IsIntegral ℤ z := by
  obtain ⟨m,s,⟨e⟩⟩ := exists_rep_decomposition ℂ S
  let P := fun i => (s i).rep
  have hn : ∃ i, (biproduct.ι P i ≫ e.inv) ≫ u ≠ 0 := by
    by_contra! hh
    apply hu
    apply (cancel_epi e.inv).mp
    apply biproduct.hom_ext'
    intro i
    rw [Limits.comp_zero, Limits.comp_zero, ← Category.assoc]
    exact hh i
  obtain ⟨i,hi⟩ := hn
  apply h X (s i).rep n b
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := (biproduct.ι P i ≫ e.inv) ≫ u)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hi⟩
  change (_ ≫ u) ≫ move X b = _
  rw [Category.assoc,he,Linear.comp_smul]

omit [BraidedCategory C] in
private theorem invertible_of_regular {W : C} (f : W ⟶ W)
    (regular : ∀ u : W ⟶ W, u ≫ f = 0 → u = 0) : IsIso f := by
  have inj : Function.Injective (Linear.rightComp ℂ W f) := by
    intro u v huv
    apply sub_eq_zero.mp
    exact regular _ (by rw [Preadditive.sub_comp,sub_eq_zero]; exact huv)
  obtain ⟨g,hg⟩ := LinearMap.surjective_of_injective inj (𝟙 W)
  change g ≫ f = 𝟙 W at hg
  refine ⟨⟨g,?_,hg⟩⟩
  apply inj
  change (f ≫ g) ≫ f = 𝟙 W ≫ f
  rw [Category.assoc,hg,Category.comp_id,Category.id_comp]

/-- A scalar outside the integral closure gives an invertible shift.
Injectivity on the endomorphism space suffices by finite dimensionality. -/
theorem shift_isIso (h : MonochromaticBraidSpectrum ℂ C)
    (hz : ¬ IsIntegral ℤ z) (X : C) (b : GroupOn n) :
    IsIso (move X b - z • 𝟙 _) := by
  apply invertible_of_regular
  intro u hu
  rw [Preadditive.comp_sub,Linear.comp_smul,Category.comp_id,sub_eq_zero] at hu
  by_contra hn
  exact hz (integral_of_eigenmap h u hn hu)

variable (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear ℂ]

/-- Restrict the spectrum to a faithfully embedded braided category. -/
theorem spectrum_of_faithful [F.Faithful] (h : MonochromaticBraidSpectrum ℂ D) :
    MonochromaticBraidSpectrum ℂ C := by
  intro X S _ n b z hz
  obtain ⟨u,hu,hn⟩ := hz.exists_hasEigenvector
  have e : u ≫ move X b = z • u := Module.End.mem_eigenspace_iff.mp hu
  let a := mapPowerIso F X n
  apply integral_of_eigenmap (X := F.obj X) (b := b) h (F.map u ≫ a.inv)
  · intro eq
    apply hn
    apply F.map_injective
    rw [F.map_zero]
    exact (cancel_mono a.inv).mp (by rw [eq,zero_comp])
  · apply (cancel_mono a.hom).mp
    have hm : a.hom ≫ F.map (move X b) = move (F.obj X) b ≫ a.hom := move_square F X b
    rw [Category.assoc,← hm,← Category.assoc,Category.assoc (F.map u),a.inv_hom_id,
      Category.comp_id,← F.map_comp,e,F.map_smul,Linear.smul_comp,Category.assoc,
      a.inv_hom_id,Category.comp_id]

/-- On images of objects the spectrum descends, with arbitrary sources in D. -/
theorem spectrum_on_image (h : MonochromaticBraidSpectrum ℂ C) (X : C) (Y : D)
    (b : GroupOn n) (hz : (braidMultiplicityAction ℂ (F.obj X) Y n b).HasEigenvalue z) :
    IsIntegral ℤ z := by
  obtain ⟨u,hu,hn⟩ := hz.exists_hasEigenvector
  have e : u ≫ move (F.obj X) b = z • u := Module.End.mem_eigenspace_iff.mp hu
  by_contra bad
  let a := mapPowerIso F X n
  have hm : a.hom ≫ F.map (move X b) = move (F.obj X) b ≫ a.hom := move_square F X b
  have := shift_isIso h bad X b
  apply hn
  apply (cancel_mono a.hom).mp
  apply (cancel_mono (F.map (move X b - z • 𝟙 _))).mp
  rw [F.map_sub,F.map_smul,F.map_id,Preadditive.comp_sub,Linear.comp_smul,Category.comp_id,
    Category.assoc,hm,← Category.assoc,e,Linear.smul_comp,sub_self,zero_comp,zero_comp]

end DiskMap
open BalancedCover
open scoped CatLib.BalancedCover.Cover
attribute [local instance] FusionCategory.center centerRigid forgetMonoidal

/-- The modular assertion suffices for every complex braided fusion category. -/
theorem braided_spectrum_of_proposition41 (h : Palcoux.Proposition41) (C : Type 1)
    [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C] :
    MonochromaticBraidSpectrum ℂ C := by
  let := SimpleClass.fintype ℂ C
  let := coverBraiding C
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  let r := ribbonCenterOfSpherical ℂ (coverPivotal C) (coverPivotal_spherical C)
  have hc := (Palcoux.proposition41_iff.mp h) (Center (Cover C)) r
    (centerRibbon_isModular (coverPivotal C) (coverPivotal_spherical C))
  let : (Center.ofBraided (Cover C)).Linear ℂ := ⟨by intros; exact Center.ext _ _ rfl⟩
  let : (Center.ofBraided (Cover C)).Additive := ⟨by intros; exact Center.ext _ _ rfl⟩
  let : (Center.ofBraided (Cover C)).Faithful := centerOfBraidedFullyFaithful.faithful
  have hs := DiskMap.spectrum_of_faithful (Center.ofBraided (Cover C)) hc
  let F := SphericalCover.forget (SphericalCover.fourthSquare (comparison (C := C)))
  let : F.Braided := {
    braided := by
      intro X Y
      change 𝟙 _ ≫ (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ 𝟙 _
      rw [Category.id_comp,Category.comp_id] }
  intro X S _ n b z hz
  exact DiskMap.spectrum_on_image F hs (⟨X,BalancedCover.lift C X⟩ : Cover C) S b hz

end CatLib.Frobenius
