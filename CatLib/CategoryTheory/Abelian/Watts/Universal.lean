/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:00:59 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Watts.Tensor


/-! # The tensor product by elements and the regular module comparison
-/

@[expose] public section
noncomputable section
namespace CatLib.Watts
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable {S R : Type u} [Ring S] [Ring R]
  {C : Type v} [Category.{u} C] [Abelian C]

open ModuleEilenbergWatts
variable {F : ModuleCat.{u} R ⥤ C}

variable [HasLimits C] [WellPowered.{u} C] [HasCoseparator C]
  (B : C) (ρ : R →+* (End B)ᵐᵒᵖ)
  {X : ModuleCat.{u} R} {Y : C}

theorem tensorHom_apply (g : (tensor B ρ).obj X ⟶ Y) (x : X) :
    (tensorHom B ρ).homEquiv X Y g x = pureTensor B ρ X x ≫ g := rfl

theorem tensor_ext {g f : (tensor B ρ).obj X ⟶ Y}
    (h : ∀ x : X, pureTensor B ρ X x ≫ g = pureTensor B ρ X x ≫ f) : g = f := by
  apply ((tensorHom B ρ).homEquiv X Y).injective
  exact ModuleCat.hom_ext (LinearMap.ext h)

/-- A balanced additive family of morphisms on B factors uniquely
through the tensor product, in the category C. -/
theorem universal (b : X →+ (B ⟶ Y))
    (hb : ∀ (a : R) (x : X), b (a • x) = (ρ a).unop.asHom ≫ b x) :
    ∃! g : (tensor B ρ).obj X ⟶ Y, ∀ x, pureTensor B ρ X x ≫ g = b x := by
  let f : X ⟶ (homFrom B ρ).obj Y :=
    ModuleCat.homEquiv.symm { __ := b, map_smul' := hb }
  let e := (tensorHom B ρ).homEquiv X Y
  refine ⟨e.symm f, fun x => ?_, fun g h => e.injective ?_⟩
  · exact congrArg (fun t => (ModuleCat.Hom.hom t) x) (e.apply_symm_apply f)
  · rw [Equiv.apply_symm_apply]
    exact ModuleCat.hom_ext (LinearMap.ext h)

/-- Evaluation at 1 identifies tensoring the regular module with B. -/
def regularIso : B ≅ (tensor B ρ).obj (regular R) where
  hom := pureTensor B ρ (regular R) (1 : R)
  inv := ((tensorHom B ρ).homEquiv _ _).symm (element
    (X := (homFrom B ρ).obj B) (𝟙 B))
  hom_inv_id := by
    rw [← tensorHom_apply, Equiv.apply_symm_apply, element_apply, one_smul]
  inv_hom_id := by
    apply tensor_ext
    intro x
    rw [← assoc, ← tensorHom_apply, Equiv.apply_symm_apply, element_apply, comp_id]
    change ((ρ x).unop.asHom ≫ 𝟙 B) ≫ _ = _
    rw [comp_id, ← balanced]
    exact congrArg (pureTensor B ρ (regular R)) (mul_one (show R from x))

theorem regularIso_comm (a : R) :
    (regularIso B ρ).hom ≫ (tensor B ρ).map (rmul a) =
      (ρ a).unop.asHom ≫ (regularIso B ρ).hom := by
  change pureTensor B ρ (regular R) (1 : R) ≫ _ = (ρ a).unop.asHom ≫ pureTensor B ρ (regular R) (1 : R)
  rw [← natural, ← balanced]
  exact congrArg (pureTensor B ρ (regular R)) ((one_mul a).trans (mul_one a).symm)

end CatLib.Watts
