/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:46:11 +08:00
-/
module

public import CatLib.TensorCategory.Module.AlgebraTensor
public import Mathlib.CategoryTheory.Monoidal.Center

/-! # The universal central map into an algebra

The full center represents central maps `UZ ⟶ A` on the Drinfeld center.
With `U ⊣ I` and a right dual of `A`, it is the equalizer of two maps
`I(A) ⇉ I(A ⊗ Aᘁ)` obtained by transposing left and right multiplication.
See A. Davydov, *Centre of an algebra* (2010), §4.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits MonObj
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] (A : C) [MonObj A]

/-- A central map `z : UZ ⟶ A` satisfies `μ(z ⊗ id) = μ(id ⊗ z)c_{Z,A}`. -/
def IsCentralMap (Z : Center C) (z : Z.1 ⟶ A) : Prop :=
  z ▷ A ≫ μ[A] = (Z.2.β A).hom ≫ A ◁ z ≫ μ[A]

/-- A full center consists of the universal central map `U(Z(A)) ⟶ A` with
its factorization property for every object of the Drinfeld center. -/
structure FullCenter where
  obj : Center C
  map : obj.1 ⟶ A
  central : IsCentralMap A obj map
  lift {Z : Center C} (z : Z.1 ⟶ A) (h : IsCentralMap A Z z) : Z ⟶ obj
  fac {Z : Center C} (z : Z.1 ⟶ A) (h : IsCentralMap A Z z) : (lift z h).f ≫ map = z
  hom_ext {Z : Center C} (f g : Z ⟶ obj) : f.f ≫ map = g.f ≫ map → f = g

namespace FullCenter
variable {A}

/-- Precomposing a central map by a morphism of half-braidings preserves centrality. -/
theorem precomp {X Y : Center C} (f : X ⟶ Y) {y : Y.1 ⟶ A} (h : IsCentralMap A Y y) :
    IsCentralMap A X (f.f ≫ y) := by
  unfold IsCentralMap at *
  rw [comp_whiskerRight, Category.assoc, h, Center.Hom.comm_assoc, whiskerLeft_comp, Category.assoc]

/-- The representing bijection sends a central morphism `f` to `ζ ∘ U(f)`. -/
def homEquiv (P : FullCenter A) (Z : Center C) :
    (Z ⟶ P.obj) ≃ {z : Z.1 ⟶ A // IsCentralMap A Z z} where
  toFun f := ⟨f.f ≫ P.map, precomp f P.central⟩
  invFun z := P.lift z.val z.property
  left_inv f := P.hom_ext _ f (P.fac _ _)
  right_inv z := Subtype.ext (P.fac z.val z.property)

variable (A) {I : C ⥤ Center C} (adj : Center.forget C ⊣ I) [HasRightDual A]
local notation "Q" => adj.comp (tensorRightAdjunction A (Aᘁ : C))

/-- Transpose the two products with the counit `UI(A) ⟶ A`. -/
def leftProduct : I.obj A ⟶ I.obj (A ⊗ Aᘁ) :=
  (Q).homEquiv _ _ (adj.counit.app A ▷ A ≫ μ[A])

/-- Transpose the product in which the algebra crosses the central factor first. -/
def rightProduct : I.obj A ⟶ I.obj (A ⊗ Aᘁ) :=
  (Q).homEquiv _ _ (((I.obj A).2.β A).hom ≫ A ◁ adj.counit.app A ≫ μ[A])

/-- An arrow to the induced object `I(A)` equalizes the two products exactly
when its adjoint `UZ ⟶ A` is central. -/
theorem equalizes_iff {Z : Center C} (g : Z ⟶ I.obj A) :
    g ≫ leftProduct A adj = g ≫ rightProduct A adj ↔ IsCentralMap A Z (g.f ≫ adj.counit.app A) := by
  unfold leftProduct rightProduct
  rw [← (Q).homEquiv_naturality_left, ← (Q).homEquiv_naturality_left,
    ((Q).homEquiv Z A).injective.eq_iff]
  change g.f ▷ A ≫ adj.counit.app A ▷ A ≫ μ[A] =
    g.f ▷ A ≫ ((I.obj A).2.β A).hom ≫ A ◁ adj.counit.app A ≫ μ[A] ↔ _
  simp only [IsCentralMap, comp_whiskerRight, whiskerLeft_comp, Category.assoc, Center.Hom.comm_assoc]

variable [HasEqualizer (leftProduct A adj) (rightProduct A adj)]

/-- The equalizer in `Z(C)` gives the full center with its universal central map. -/
def ofAdjunction : FullCenter A where
  obj := equalizer (leftProduct A adj) (rightProduct A adj)
  map := (equalizer.ι (leftProduct A adj) (rightProduct A adj)).f ≫ adj.counit.app A
  central := (equalizes_iff A adj _).mp (equalizer.condition ..)
  lift {Z} z h := equalizer.lift (adj.homEquiv Z A z) ((equalizes_iff A adj _).mpr (by
    have e := (adj.homEquiv Z A).symm_apply_apply z
    rw [Adjunction.homEquiv_counit] at e
    exact e.symm ▸ h))
  fac {Z} z h := by
    rw [← Category.assoc, ← Center.comp_f, equalizer.lift_ι]
    exact (adj.homEquiv Z A).symm_apply_apply z
  hom_ext {Z} f g e := by
    apply equalizer.hom_ext
    apply (adj.homEquiv Z A).symm.injective
    simpa only [Adjunction.homEquiv_counit, Center.comp_f, Center.forget_map, Category.assoc] using e

end FullCenter
end CatLib
