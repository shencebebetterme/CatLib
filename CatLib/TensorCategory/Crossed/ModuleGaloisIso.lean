/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:49:41 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.Descent

/-! # The Galois isomorphism on arbitrary modules

For a separable Galois algebra the maps `m ⊗ a ↦ m ρ(g⁻¹)(a)` identify
`M ⊗ A` with a sum of copies of `M`. This extends the free Galois
isomorphism by naturality along a free presentation with a section.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra

open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C G : Type*} [Category* C] [MonoidalCategory C] [Group G]
    (A : Mon C) (ρ : G →* End A)

/-- The component indexed by `g` uses exactly the action of the twisted module. -/
abbrev chargeProjection (M : RightModules A.X) (g : G) : M.A ⊗ A.X ⟶ M.A :=
  M.A ◁ actHom A ρ g⁻¹ ≫ M.a

@[reassoc] theorem chargeProjection_natural {M N : RightModules A.X} (f : M ⟶ N) (g : G) :
    f.f ▷ A.X ≫ chargeProjection A ρ N g = chargeProjection A ρ M g ≫ f.f :=
  RightModules.hom_comm A.X ((twist A ρ g).map f)

variable [Finite G] [Abelian C] [MonoidalPreadditive C] [RigidCategory C]
    [IsIso (canonicalMap A ρ)] (sep : IsSeparableAlgebraObject A.X) (M : RightModules A.X)

/-- The Galois isomorphism on a right module with no freeness assumption. -/
def moduleGaloisIso : M.A ⊗ A.X ≅ ⨁ fun _ : G => M.A := by
  let r := (RightModules.nonempty_freeRetract sep M).some
  let e := freeGaloisIso A ρ M.A
  let p := biproduct.lift (chargeProjection A ρ M)
  let i := biproduct.map (fun _ : G => r.i.f)
  let j := biproduct.map (fun _ : G => r.r.f)
  have hi : p ≫ i = r.i.f ▷ A.X ≫ e.hom := by
    apply biproduct.hom_ext
    intro g
    erw [Category.assoc, Category.assoc, freeGaloisIso_π A ρ M.A]
    dsimp only [p, i]
    rw [biproduct.map_π, biproduct.lift_π_assoc]
    exact (chargeProjection_natural A ρ r.i g).symm
  have hj : r.r.f ▷ A.X ≫ p = e.hom ≫ j := by
    apply biproduct.hom_ext
    intro g
    dsimp only [p, j]
    erw [Category.assoc, Category.assoc, biproduct.lift_π, biproduct.map_π,
      ← Category.assoc e.hom, freeGaloisIso_π A ρ M.A]
    exact chargeProjection_natural A ρ r.r g
  have hr : r.i.f ≫ r.r.f = 𝟙 M.A := congrArg Monad.Algebra.Hom.f r.retract
  refine ⟨p, i ≫ e.inv ≫ r.r.f ▷ A.X, ?_, ?_⟩
  · rw [← Category.assoc, hi, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, hr,
      id_whiskerRight]
  · rw [Category.assoc, Category.assoc, hj, Iso.inv_hom_id_assoc]
    apply biproduct.hom_ext
    intro g
    simp [i, j, hr]

@[reassoc] theorem moduleGaloisIso_π (g : G) :
    (moduleGaloisIso A ρ sep M).hom ≫ biproduct.π _ g = chargeProjection A ρ M g :=
  biproduct.lift_π _ _

/-- The injection of the degree-`g` summand before applying any crossing. -/
def chargeInclusion (g : G) : M.A ⟶ M.A ⊗ A.X :=
  biproduct.ι (fun _ : G => M.A) g ≫ (moduleGaloisIso A ρ sep M).inv

@[reassoc] theorem chargeInclusion_projection (g : G) :
    chargeInclusion A ρ sep M g ≫ chargeProjection A ρ M g = 𝟙 M.A := by
  rw [chargeInclusion, ← moduleGaloisIso_π A ρ sep, Category.assoc, Iso.inv_hom_id_assoc]
  exact biproduct.ι_π_self ..

@[reassoc] theorem chargeInclusion_projection_ne {g h : G} (ne : g ≠ h) :
    chargeInclusion A ρ sep M g ≫ chargeProjection A ρ M h = 0 := by
  rw [chargeInclusion, ← moduleGaloisIso_π A ρ sep, Category.assoc, Iso.inv_hom_id_assoc]
  exact biproduct.ι_π_ne _ ne

include sep in
theorem chargeProjection_ext {X : C} {f g : X ⟶ M.A ⊗ A.X}
    (h : ∀ a : G, f ≫ chargeProjection A ρ M a = g ≫ chargeProjection A ρ M a) : f = g := by
  apply (cancel_mono (moduleGaloisIso A ρ sep M).hom).mp
  apply biproduct.hom_ext
  intro a
  rw [Category.assoc, Category.assoc, moduleGaloisIso_π, h]

theorem chargeInclusion_ext {X : C} {f g : M.A ⊗ A.X ⟶ X}
    (h : ∀ a : G, chargeInclusion A ρ sep M a ≫ f = chargeInclusion A ρ sep M a ≫ g) :
    f = g := by
  apply (cancel_epi (moduleGaloisIso A ρ sep M).inv).mp
  apply biproduct.hom_ext'
  intro a
  simpa only [chargeInclusion, Category.assoc] using h a

end CatLib.GaloisAlgebra
