/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:35:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.AdjointEnd

/-! # Tensor products of adjoint ends via rigid adjunctions -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

namespace Universal
variable {A : C} {π : ∀ X : C, A ⟶ X ⊗ (Xᘁ)} (h : Universal π)
    {B U : C}
include h

theorem ext {a b : B ⟶ A} (e : ∀ X, a ≫ π X = b ≫ π X) : a = b := by
  have d : Dinatural (fun X => b ≫ π X) := by
    intro X Y f
    rw [assoc,assoc,h.dinat]
  exact (h.universal _ d).unique e (fun _ => rfl)

theorem ext_left {a b : B ⟶ U ⊗ A} (e : ∀ X, a ≫ U ◁ π X = b ≫ U ◁ π X) : a = b := by
  apply (tensorLeftHomEquiv B U (Uᘁ) A).symm.injective
  apply h.ext
  intro X
  apply (tensorLeftHomEquiv B U (Uᘁ) _).injective
  rw [tensorLeftHomEquiv_naturality,tensorLeftHomEquiv_naturality,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply,e]

theorem ext_right {a b : B ⟶ A ⊗ U} (e : ∀ X, a ≫ π X ▷ U = b ≫ π X ▷ U) : a = b := by
  apply (tensorRightHomEquiv B (ᘁU) U A).symm.injective
  apply h.ext
  intro X
  apply (tensorRightHomEquiv B (ᘁU) U _).injective
  rw [tensorRightHomEquiv_naturality,tensorRightHomEquiv_naturality,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply,e]

theorem left (p : ∀ X, B ⟶ U ⊗ (X ⊗ (Xᘁ)))
    (d : ∀ {X Y : C} (f : X ⟶ Y), p X ≫ U ◁ (f ▷ (Xᘁ)) = p Y ≫ U ◁ (Y ◁ (fᘁ))) :
    ∃ a : B ⟶ U ⊗ A, ∀ X, a ≫ U ◁ π X = p X := by
  let q := fun X => (tensorLeftHomEquiv B U (Uᘁ) _).symm (p X)
  have e : Dinatural q := by
    intro X Y f
    apply (tensorLeftHomEquiv B U (Uᘁ) _).injective
    rw [tensorLeftHomEquiv_naturality,tensorLeftHomEquiv_naturality]
    simp only [q,Equiv.apply_symm_apply,d f]
  obtain ⟨a,ha,_⟩ := h.universal _ e
  exact ⟨tensorLeftHomEquiv _ _ _ _ a,fun X => by
    rw [← tensorLeftHomEquiv_naturality,ha]; exact Equiv.apply_symm_apply _ _⟩

theorem right (p : ∀ X, B ⟶ (X ⊗ (Xᘁ)) ⊗ U)
    (d : ∀ {X Y : C} (f : X ⟶ Y), p X ≫ (f ▷ (Xᘁ)) ▷ U = p Y ≫ (Y ◁ (fᘁ)) ▷ U) :
    ∃ a : B ⟶ A ⊗ U, ∀ X, a ≫ π X ▷ U = p X := by
  let q := fun X => (tensorRightHomEquiv B (ᘁU) U _).symm (p X)
  have e : Dinatural q := by
    intro X Y f
    apply (tensorRightHomEquiv B (ᘁU) U _).injective
    rw [tensorRightHomEquiv_naturality,tensorRightHomEquiv_naturality]
    simp only [q,Equiv.apply_symm_apply,d f]
  obtain ⟨a,ha,_⟩ := h.universal _ e
  exact ⟨tensorRightHomEquiv _ _ _ _ a,fun X => by
    rw [← tensorRightHomEquiv_naturality,ha]; exact Equiv.apply_symm_apply _ _⟩

theorem pair (p : ∀ X Y, B ⟶ (X ⊗ (Xᘁ)) ⊗ (Y ⊗ (Yᘁ)))
    (l : ∀ {X Z : C} (f : X ⟶ Z) (Y), p X Y ≫ (f ▷ (Xᘁ)) ▷ (Y ⊗ (Yᘁ)) =
      p Z Y ≫ (Z ◁ (fᘁ)) ▷ (Y ⊗ (Yᘁ)))
    (r : ∀ X {Y Z : C} (f : Y ⟶ Z), p X Y ≫ (X ⊗ (Xᘁ)) ◁ (f ▷ (Yᘁ)) =
      p X Z ≫ (X ⊗ (Xᘁ)) ◁ (Z ◁ (fᘁ))) :
    ∃! a : B ⟶ A ⊗ A, ∀ X Y, a ≫ (π X ⊗ₘ π Y) = p X Y := by
  choose b hb using fun X => h.left (p X) (r X)
  have d {X Z : C} (f : X ⟶ Z) : b X ≫ (f ▷ (Xᘁ)) ▷ A = b Z ≫ (Z ◁ (fᘁ)) ▷ A := by
    apply h.ext_left
    intro Y
    rw [assoc,assoc,← whisker_exchange,← whisker_exchange,← assoc,← assoc (b Z),hb,hb,l]
  obtain ⟨a,ha⟩ := h.right b d
  refine ⟨a,fun X Y => ?_,fun c hc => ?_⟩
  · rw [MonoidalCategory.tensorHom_def,← assoc,ha,hb]
  apply h.ext_right
  intro X
  apply h.ext_left
  intro Y
  rw [assoc,← MonoidalCategory.tensorHom_def,hc,ha,hb]

end Universal
end CatLib.AdjointEnd
