/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:39:43 +08:00
-/
module

public import CatLib.FusionCategory.Center.Rigid
public import CatLib.FusionCategory.Center.FullCenterLagrangian

/-! # Lifting a stable kernel to the Drinfeld center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {Z : Center C} {K : C} (i : K ⟶ Z.1)
  (c : ∀ X : C, K ⊗ X ⟶ X ⊗ K)
  (comm : ∀ X, c X ≫ X ◁ i = i ▷ X ≫ (Z.2.β X).hom)

include comm in
/-- A crossing restricting the ambient half-braiding to a subobject is
automatically coherent and invertible. -/
def halfBraidingOfSubobject [∀ X : C, Mono (X ◁ i)] : HalfBraiding K := by
  refine halfBraidingOfLax c ?_ ?_ ?_
  · intro X Y f
    apply (cancel_mono (Y ◁ i)).mp
    rw [Category.assoc,comm,Category.assoc,← whisker_exchange f i,← Category.assoc (c X),comm,
      Category.assoc,← Z.2.naturality,← Category.assoc,whisker_exchange,Category.assoc]
  · apply (cancel_mono ((𝟙_ C) ◁ i)).mp
    rw [comm,HalfBraiding.β_unit_hom,Category.assoc,← leftUnitor_inv_naturality,
      ← Category.assoc,rightUnitor_naturality,Category.assoc]
  · intro X Y
    apply (cancel_mono ((X ⊗ Y) ◁ i)).mp
    simp only [Category.assoc,comm,HalfBraiding.monoidal]
    rw [← associator_inv_naturality_right]
    erw [← whiskerLeft_comp_assoc,comm,whiskerLeft_comp]
    simp only [Category.assoc]
    erw [← associator_naturality_middle_assoc,← comp_whiskerRight_assoc,comm,
      comp_whiskerRight,Category.assoc,← associator_inv_naturality_left_assoc]

/-- A test map need not be central. It is enough that its kernel is stable. -/
theorem central_kernel [Abelian C] [∀ X : C, (tensorLeft X).Additive]
    [∀ X : C, PreservesFiniteLimits (tensorLeft X)]
    {V : C} (p : Z.1 ⟶ V)
    (stable : ∀ X, kernel.ι p ▷ X ≫ (Z.2.β X).hom ≫ X ◁ p = 0) :
    ∃ (W : Center C) (f : W ⟶ Z), f.f ≫ p = 0 ∧ (f.f = 0 → Mono p) := by
  let c (X : C) := kernel.lift ((tensorLeft X).map p) (kernel.ι p ▷ X ≫ (Z.2.β X).hom)
    (by rw [Category.assoc]; exact stable X) ≫ inv (kernelComparison p (tensorLeft X))
  have h (X : C) : c X ≫ X ◁ kernel.ι p = kernel.ι p ▷ X ≫ (Z.2.β X).hom := by
    change c X ≫ (tensorLeft X).map (kernel.ι p) = _
    rw [← kernelComparison_comp_ι]
    simp [c]
  let (X : C) : Mono (X ◁ kernel.ι p) := inferInstanceAs (Mono ((tensorLeft X).map (kernel.ι p)))
  let W : Center C := ⟨kernel p,halfBraidingOfSubobject (Z := Z) (kernel.ι p) c h⟩
  let f : W ⟶ Z := ⟨kernel.ι p,fun X => (h X).symm⟩
  refine ⟨W,f,kernel.condition _,fun e => ?_⟩
  have t : kernel.ι p = 0 := e
  apply Preadditive.mono_of_isZero_kernel
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono (kernel.ι p)).mp
  rw [Category.id_comp,zero_comp,t]

end CatLib.FusionCenter
