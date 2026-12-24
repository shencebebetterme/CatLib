/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:16:20 +08:00
-/
module

public import CatLib.FusionCategory.Center.CentralProjection
public import CatLib.FusionCategory.Dimension.GaloisDimension

/-! # Spherical transfer averaging as a central projection

We identify the dimension-weighted sum of transfers with the
canonical projection on functionals, multiplied by the global dimension.
Evaluating on a vector gives the pairing of the two central projections.
This is the single-object formula behind Proposition 4.3 of Etingof,
Nikshych and Ostrik.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Category MonoidalCategory CharacterProjector Semisimple
open scoped Classical
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
  (p : PivotalStructure C) (hs : p.IsSpherical)

theorem transfer_test (Z : Center C) (f : Z.1 ⟶ 𝟙_ C)
    (u : 𝟙_ (Center C) ⟶ Z) (X : C) :
    pair u.f (transfer p X Z f) = pivotalDimension ℂ p X * pair u.f f := by
  let a : 𝟙_ (Center C) ⟶ 𝟙_ (Center C) := pair u.f f • 𝟙 _
  have e : u.f ≫ f = a.f := (pair_eq _ _).symm
  apply (pair_iff _ _).mpr
  rw [← transfer_precomp,e,transfer_central,mul_smul]
  rfl

variable [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "G" => (∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2)

def sphericalAverage (Z : Center C) (f : Z.1 ⟶ 𝟙_ C) : Z.1 ⟶ 𝟙_ C :=
  ∑ i : I, pivotalDimension ℂ p i.rep • transfer p i.rep Z f

include hs

theorem sphericalAverage_central (Z : Center C) (f : Z.1 ⟶ 𝟙_ C) :
    ∃ g : Z ⟶ 𝟙_ (Center C), g.f = sphericalAverage p Z f := by
  let s := (functionalEquiv Z).symm f
  have eq : sphericalAverage p Z f =
      functionalEquiv Z (s ≫ transferSum p (pivotalCharacter p)) := by
    simp only [transferSum,Preadditive.comp_sum,map_sum,map_smul,Linear.comp_smul,
      pivotalCharacter_of,functionalEquiv_transfer,s,LinearEquiv.apply_symm_apply,
      sphericalAverage]
  rw [eq]
  apply central_of_transfer p
  intro i
  have hd : pivotalDimension ℂ p (i.repᘁ : C) = pivotalDimension ℂ p i.rep :=
    congrArg (TensorCategory.unitEndEquiv C ℂ).symm (hs i.rep).symm
  rw [assoc,transferSum_comp_dual,pivotalCharacter_of,hd,Linear.comp_smul]

theorem sphericalAverage_eq (Z : Center C) (f : Z.1 ⟶ 𝟙_ C) :
    sphericalAverage p Z f = G • (projectFunctional Z f).f := by
  obtain ⟨g,hg⟩ := sphericalAverage_central p hs Z f
  have e : g = G • projectFunctional Z f := by
    let : Simple (𝟙_ (Center C)) := FusionCategory.simpleUnit ℂ
    apply (simplePairingEquiv ℂ (𝟙_ (Center C)) Z).injective
    apply LinearMap.ext
    intro u
    change pair u g = pair u (G • projectFunctional Z f)
    rw [← pair_forget,hg,sphericalAverage,map_sum,map_smul,pair_projectFunctional,
      smul_eq_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul,smul_eq_mul,transfer_test,pow_two,mul_assoc]
  rw [← hg,e]
  rfl

theorem coefficient_average (Z : Center C) (u : 𝟙_ C ⟶ Z.1) (f : Z.1 ⟶ 𝟙_ C) :
    ∑ i : I, pivotalDimension ℂ p i.rep * coefficient p Z u f i.rep =
      G * pair (projectVector Z u) (projectFunctional Z f) := by
  have e := congrArg (pair u) (sphericalAverage_eq p hs Z f)
  simp only [sphericalAverage,map_sum,map_smul,smul_eq_mul] at e
  rw [pair_projectVector]
  exact e

end CatLib.FusionCenter
