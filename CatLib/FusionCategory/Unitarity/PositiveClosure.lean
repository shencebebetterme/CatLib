/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:21:44 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.PositiveSum
public import CatLib.FusionCategory.Center.AnnularAverage
public import CatLib.FusionCategory.Unitarity.PseudoUnitary

/-! # Positivity of the pivotal partial trace over a simple strand

The chosen rigidity maps need not be standard. For a simple strand the
positive pivotal cap is a positive multiple of the adjoint of its cup.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory Category MonoidalCategory FusionCenter
open CStarCategory UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]
variable (p : PivotalStructure C)

theorem pivotalCap_eq_dagger {X : C} [Simple X] {d : ℝ} (hd : 0 < d)
    (h : pivotalDimension ℂ p X = (d : ℂ)) :
    ∃ a : ℝ, 0 < a ∧ pivotalCap p X = (a : ℂ) • dagger (η_ X (Xᘁ)) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let u := η_ X (Xᘁ)
  have nu : u ≠ 0 := (exactPairing_maps_ne_zero X (Xᘁ : C) (id_nonzero X)).1
  obtain ⟨b,hb,t⟩ := UnitaryFusionCategory.positive_length_sq u nu
  let e := (tensorRightHomLinearEquiv ℂ (𝟙_ C) X (Xᘁ) X).symm ≪≫ₗ
    Linear.homCongr ℂ (λ_ X) (Iso.refl X)
  have one := e.finrank_eq.trans (finrank_endomorphism_simple_eq_one ℂ X)
  obtain ⟨c,eq⟩ := (finrank_eq_one_iff_of_nonzero' u nu).mp one (dagger (pivotalCap p X))
  have k := congrArg dagger eq
  rw [dagger_smul,DaggerCategory.dagger_dagger] at k
  have v : u ≫ pivotalCap p X = pivotalDimension ℂ p X • 𝟙 _ :=
    quantumDimension_asHom ℂ (p.iso.hom.app X)
  rw [← k,Linear.comp_smul,t,smul_smul,h] at v
  have r : star c = ((d / b : ℝ) : ℂ) := by
    rw [Complex.ofReal_div,eq_div_iff (Complex.ofReal_ne_zero.mpr hb.ne')]
    exact smul_left_injective ℂ (id_nonzero (𝟙_ C)) v
  exact ⟨_,div_pos hd hb,by rw [← k,r]⟩

theorem positive_closure {X A : C} [Simple X] {d : ℝ} (hd : 0 < d)
    (h : pivotalDimension ℂ p X = (d : ℂ)) {f : A ⊗ X ⟶ A ⊗ X} (hf : Positive f) :
    Positive (pivotalRightClosure p f) := by
  obtain ⟨a,ha,cap⟩ := pivotalCap_eq_dagger p hd h
  have t := ((positive_whisker hf (Xᘁ : C)).sandwich
    (Crossing.start (η_ X (Xᘁ)) A)).real_smul ha.le
  have j : dagger (α_ A X (Xᘁ : C)).inv = (α_ A X (Xᘁ : C)).hom :=
    (associator_unitary _ _ _).symm
  have k : dagger (ρ_ A).inv = (ρ_ A).hom := (rightUnitor_unitary _).symm
  simpa only [pivotalRightClosure,cap,MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp,Linear.comp_smul,Crossing.start,DaggerCategory.dagger_comp,
    j,k,dagger_whiskerLeft,assoc] using t

end CatLib.Unitary
