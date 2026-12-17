/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:33:37 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.Galois

/-! # Descent of morphisms through a Galois algebra

A fixed map `f : X ⟶ Y ⊗ A` has equal images after inserting the unit
in either tensor slot of `A ⊗ A`. The Galois map detects this equality.
A splitting of the algebra unit then recovers the unique map `X ⟶ Y`
inducing `f`. Applying this to the images of the generators proves
full faithfulness of the comparison `C ⥤ (C_A)ᴳ`.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory MonoidalCategory Limits MonObj
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C G : Type*} [Category* C] [MonoidalCategory C] [Group G]
  (A : Mon C) (ρ : G →* End A)

section Split
variable [IsSplitMono η[A.X]]

/-- The canonical generators of a free right module. -/
def generators (X : C) : X ⟶ X ⊗ A.X := (ρ_ X).inv ≫ X ◁ η[A.X]

/-- A choice of projection back to the generators, made using the split unit. -/
def projection (X : C) : X ⊗ A.X ⟶ X := X ◁ retraction η[A.X] ≫ (ρ_ X).hom

@[reassoc (attr := simp)] theorem generators_projection (X : C) :
    generators A X ≫ projection A X = 𝟙 X := by
  rw [generators, projection, Category.assoc, ← whiskerLeft_comp_assoc, IsSplitMono.id,
    whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

omit [IsSplitMono η[A.X]] in
@[reassoc] theorem generators_natural {X Y : C} (f : X ⟶ Y) :
    generators A X ≫ f ▷ A.X = f ≫ generators A Y := by
  rw [generators, generators, Category.assoc, whisker_exchange, rightUnitor_inv_naturality_assoc]

omit [IsSplitMono η[A.X]] in
@[reassoc] theorem generators_fixed (X : C) (g : G) :
    generators A X ≫ X ◁ actHom A ρ g = generators A X := by
  rw [generators, Category.assoc, ← whiskerLeft_comp, IsMonHom.one_hom]

end Split

variable [Finite G] [Abelian C] [RigidCategory C] [IsIso (canonicalMap A ρ)]

/-- The two cofaces agree on a map fixed under every `1 ⊗ ρ(g)`. -/
theorem equal_cofaces {X Y : C} (f : X ⟶ Y ⊗ A.X)
    (hf : ∀ g, f ≫ Y ◁ actHom A ρ g = f) :
    f ≫ Y ◁ ((λ_ A.X).inv ≫ η[A.X] ▷ A.X) =
      f ≫ Y ◁ ((ρ_ A.X).inv ≫ A.X ◁ η[A.X]) := by
  apply (cancel_mono (Y ◁ canonicalMap A ρ)).mp
  let := (tensorLeftAdjunction Y Yᘁ).isRightAdjoint
  apply (isLimitOfPreserves (tensorLeft Y)
    (biproduct.isLimit (fun _ : G => A.X))).hom_ext
  rintro ⟨g⟩
  change _ ≫ Y ◁ biproduct.π (fun _ : G => A.X) g = _ ≫ Y ◁ biproduct.π (fun _ : G => A.X) g
  simp only [Category.assoc, ← whiskerLeft_comp, canonicalMap_left, canonicalMap_right,
    hf, whiskerLeft_id, Category.comp_id]

variable [IsSplitMono η[A.X]]

/-- A `G`-fixed map to `Y ⊗ A` factors through the generators of the free module. -/
theorem fixed_factor {X Y : C} (f : X ⟶ Y ⊗ A.X)
    (hf : ∀ g, f ≫ Y ◁ actHom A ρ g = f) :
    (f ≫ projection A Y) ≫ generators A Y = f := by
  let r := retraction η[A.X]
  have h := congrArg (· ≫ Y ◁ (r ▷ A.X ≫ (λ_ A.X).hom)) (equal_cofaces A ρ f hf)
  have h₁ : ((λ_ A.X).inv ≫ η[A.X] ▷ A.X) ≫ r ▷ A.X ≫ (λ_ A.X).hom = 𝟙 A.X := by
    rw [Category.assoc, ← comp_whiskerRight_assoc, show η[A.X] ≫ r = 𝟙 _ from IsSplitMono.id _,
      id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  have h₂ : ((ρ_ A.X).inv ≫ A.X ◁ η[A.X]) ≫ r ▷ A.X ≫ (λ_ A.X).hom = r ≫ η[A.X] := by
    rw [Category.assoc, whisker_exchange_assoc, leftUnitor_naturality]
    monoidal
  rw [Category.assoc, Category.assoc f, ← whiskerLeft_comp, ← whiskerLeft_comp, h₁, h₂,
    whiskerLeft_id, Category.comp_id] at h
  simpa only [projection, generators, r, Category.assoc, Iso.hom_inv_id_assoc,
    whiskerLeft_comp] using h.symm

omit [IsSplitMono η[A.X]] [IsIso (canonicalMap A ρ)] [Finite G] [Abelian C] [RigidCategory C] in
/-- An equivariant map of free right modules takes generators to fixed maps. -/
theorem image_generators_fixed {X Y : C}
    (f : (comparison A ρ).obj X ⟶ (comparison A ρ).obj Y) (g : G) :
    letI := action A ρ
    (generators A X ≫ f.hom.f) ≫ Y ◁ actHom A ρ g = generators A X ≫ f.hom.f := by
  let := action A ρ
  have e : X ◁ actHom A ρ g ≫ f.hom.f = f.hom.f ≫ Y ◁ actHom A ρ g :=
    congrArg Monad.Algebra.Hom.f (f.comm g)
  rw [Category.assoc, ← e, generators_fixed_assoc]

/-- The comparison is fully faithful over a split Galois algebra. The
inverse on morphisms restricts a module map to its fixed generators. -/
def fullyFaithful : (comparison A ρ).FullyFaithful := by
  letI := action A ρ
  exact {
    preimage {X Y} f := generators A X ≫ f.hom.f ≫ projection A Y
    map_preimage {X Y} f := by
      apply EquivariantObject.Hom.ext
      apply ((RightModules.freeAdjunction A.X).homEquiv X ((rightModuleMonad A.X).free.obj Y)).injective
      simp only [RightModules.freeAdjunction, Monad.adj, Adjunction.mkOfHomEquiv_homEquiv,
        Equiv.coe_fn_mk]
      change generators A X ≫ (generators A X ≫ f.hom.f ≫ projection A Y) ▷ A.X =
        generators A X ≫ f.hom.f
      rw [generators_natural, ← Category.assoc (generators A X) f.hom.f]
      exact fixed_factor A ρ _ (image_generators_fixed A ρ f)
    preimage_map {X Y} f := by
      change generators A X ≫ f ▷ A.X ≫ projection A Y = f
      rw [generators_natural_assoc, generators_projection, Category.comp_id] }

end CatLib.GaloisAlgebra
