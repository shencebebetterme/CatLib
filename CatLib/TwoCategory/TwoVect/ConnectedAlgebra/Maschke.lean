/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:23:07 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.ConnectedAlgebra.Section
public import CatLib.FusionCategory.Center.MultifusionMaschke

/-! # Splitting the bimodule counit in characteristic zero

The multifusion Maschke theorem makes every central object injective.
Apply this to the kernel of an epimorphism to get projectivity, then
transport projectivity of the unit through the regular center equivalence.
This discharges the splitting part of separability once the bimodule
lift of the multiplication adjunction has been constructed.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

/-- A retraction of the kernel gives a section of the epimorphism. -/
private theorem split_of_injective_kernel {C : Type*} [Category* C] [Abelian C]
    {X Y : C} (p : X ⟶ Y) [Epi p] [Injective (kernel p)] :
    ∃ s : Y ⟶ X, s ≫ p = 𝟙 Y := by
  let r := Injective.factorThru (𝟙 (kernel p)) (kernel.ι p)
  have hr : kernel.ι p ≫ r = 𝟙 _ := Injective.comp_factorThru _ _
  have h : kernel.ι p ≫ (𝟙 X - r ≫ kernel.ι p) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hr, Category.id_comp, sub_self]
  refine ⟨Abelian.epiDesc p _ h, (cancel_epi p).mp ?_⟩
  rw [← Category.assoc, Abelian.comp_epiDesc, Preadditive.sub_comp, Category.assoc,
    kernel.condition, comp_zero, sub_zero, Category.id_comp, Category.comp_id]

/-- Over an algebraically closed field of characteristic zero the center
of a multifusion category has projective objects throughout. -/
theorem center_projective (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [MultifusionCategory k C] (Z : Center C) : Projective Z where
  factors := fun f p _ => by
    let := FusionCenter.injective_of_multifusion k (kernel p)
    obtain ⟨s, h⟩ := split_of_injective_kernel p
    exact ⟨f ≫ s, by rw [Category.assoc, h, Category.comp_id]⟩

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (A : AlgebraObject k) [RigidCategory A.toMonoidal.base.carrier]
local notation "D" => A.toMonoidal.base.carrier

/-- The given algebra supplies the multiplication and its right adjoint.
Every compatible bimodule lift of the counit has a bimodule section. -/
theorem AlgebraObject.mulCounit_section_charZero
    (F : BimoduleFunctor D D D D)
    (i : F.toFunctor ≅ (rightAdjointData A.algebra.mul).1.obj ⋙ A.algebra.mul.obj)
    (ε : F ⟶ BimoduleFunctor.id D D D) (w : ε.hom = i.hom ≫ A.mulAdjunction.counit) :
    ∃ s : BimoduleFunctor.id D D D ⟶ F, s ≫ ε = 𝟙 _ := by
  let := A.toMonoidal.isMultifusion
  let := MultifusionCategory.ofExisting k D
  let := center_projective k (𝟙_ (Center D))
  exact A.mulCounit_section A.mulAdjunction F i ε w

end CatLib.TwoCategory.TwoVect
