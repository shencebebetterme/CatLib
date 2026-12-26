/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.CategoryTheory.Monoidal.Fusion.Dualizable
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

@[expose] public section
universe w v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

namespace CategoryTheory

open MonoidalCategory MonoidalLeftAction MonoidalRightAction MonObj Functor.LaxLeftLinear
  Functor.LaxRightLinear

attribute [local instance] endofunctorMonoidalCategory

section Separable

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (B : D) [MonObj B]

@[simps, instance_reducible]
def ModObj.tensorRight (X : D) [ModObj B X] (d : D) : ModObj B (X ⊗ d) where
  smul := (α_ B X d).inv ≫ γ[B, X] ▷ d
  one_smul := by
    change η[B] ▷ (X ⊗ d) ≫ (α_ B X d).inv ≫ γ[B, X] ▷ d = (λ_ (X ⊗ d)).hom
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight,
      show η[B] ▷ X ≫ γ[B, X] = (λ_ X).hom from ModObj.one_smul_self B X, leftUnitor_tensor_hom]
  mul_smul := by
    change μ[B] ▷ (X ⊗ d) ≫ (α_ B X d).inv ≫ γ[B, X] ▷ d =
      (α_ B B (X ⊗ d)).hom ≫ B ◁ ((α_ B X d).inv ≫ γ[B, X] ▷ d) ≫ (α_ B X d).inv ≫ γ[B, X] ▷ d
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, show μ[B] ▷ X ≫ γ[B, X] =
      (α_ B B X).hom ≫ B ◁ γ[B, X] ≫ γ[B, X] from ModObj.mul_smul_self B X]
    monoidal

attribute [local aesop safe apply (rule_sets := [CategoryTheory])] Mod.hom_ext

@[instance_reducible]
def Mod.rightActionStruct : MonoidalRightActionStruct D (Mod D B) where
  actionObj N d := { X := N.X ⊗ d, mod := ModObj.tensorRight B N.X d }
  actionHomLeft {N N'} f d := Mod.Hom.mk' (f.hom ▷ d) (by
    change ((α_ B N.X d).inv ≫ γ[B, N.X] ▷ d) ≫ f.hom ▷ d =
      B ◁ (f.hom ▷ d) ≫ (α_ B N'.X d).inv ≫ γ[B, N'.X] ▷ d
    rw [Category.assoc, ← comp_whiskerRight, show γ[B, N.X] ≫ f.hom = B ◁ f.hom ≫ γ[B, N'.X] from
      IsModHom.smul_hom, comp_whiskerRight, associator_inv_naturality_middle_assoc])
  actionHomRight N _ _ g := Mod.Hom.mk' (N.X ◁ g) (by
    change ((α_ B N.X _).inv ≫ γ[B, N.X] ▷ _) ≫ N.X ◁ g =
      B ◁ (N.X ◁ g) ≫ (α_ B N.X _).inv ≫ γ[B, N.X] ▷ _
    rw [Category.assoc, ← whisker_exchange, associator_inv_naturality_right_assoc]
    rfl)
  actionAssocIso N d d' :=
    { hom := Mod.Hom.mk' (α_ N.X d d').inv (by
        change ((α_ B N.X (d ⊗ d')).inv ≫ γ[B, N.X] ▷ (d ⊗ d')) ≫ (α_ N.X d d').inv =
          B ◁ (α_ N.X d d').inv ≫ (α_ B (N.X ⊗ d) d').inv ≫
            ((α_ B N.X d).inv ≫ γ[B, N.X] ▷ d) ▷ d'
        monoidal)
      inv := Mod.Hom.mk' (α_ N.X d d').hom (by
        change ((α_ B (N.X ⊗ d) d').inv ≫ ((α_ B N.X d).inv ≫ γ[B, N.X] ▷ d) ▷ d') ≫
          (α_ N.X d d').hom =
            B ◁ (α_ N.X d d').hom ≫ (α_ B N.X (d ⊗ d')).inv ≫ γ[B, N.X] ▷ (d ⊗ d')
        monoidal)
      hom_inv_id := Mod.hom_ext _ _ (α_ N.X d d').inv_hom_id
      inv_hom_id := Mod.hom_ext _ _ (α_ N.X d d').hom_inv_id }
  actionUnitIso N :=
    { hom := Mod.Hom.mk' (ρ_ N.X).hom (by
        change ((α_ B N.X (𝟙_ D)).inv ≫ γ[B, N.X] ▷ 𝟙_ D) ≫ (ρ_ N.X).hom =
          B ◁ (ρ_ N.X).hom ≫ γ[B, N.X]
        simp only [Category.assoc, rightUnitor_naturality, whiskerLeft_rightUnitor]
        rfl)
      inv := Mod.Hom.mk' (ρ_ N.X).inv (by
        change γ[B, N.X] ≫ (ρ_ N.X).inv =
          B ◁ (ρ_ N.X).inv ≫ (α_ B N.X (𝟙_ D)).inv ≫ γ[B, N.X] ▷ 𝟙_ D
        simp only [rightUnitor_inv_naturality, whiskerLeft_rightUnitor_inv, Category.assoc,
          Iso.hom_inv_id_assoc]
        rfl)
      hom_inv_id := Mod.hom_ext _ _ (ρ_ N.X).hom_inv_id
      inv_hom_id := Mod.hom_ext _ _ (ρ_ N.X).inv_hom_id }

instance Mod.rightAction : MonoidalRightAction D (Mod D B) where
  toMonoidalRightActionStruct := Mod.rightActionStruct B
  actionHom_def _ _ := rfl
  actionHomRight_id d N := Mod.hom_ext _ _ (whiskerLeft_id N.X d)
  id_actionHomLeft d N := Mod.hom_ext _ _ (id_whiskerRight N.X d)
  actionHom_comp {d d' d''} {N N' N''} f₁ f₂ g₁ g₂ := Mod.hom_ext _ _ (by
    change (f₁.hom ≫ f₂.hom) ▷ d ≫ N''.X ◁ (g₁ ≫ g₂) =
      (f₁.hom ▷ d ≫ N'.X ◁ g₁) ≫ f₂.hom ▷ d' ≫ N''.X ◁ g₂
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, whisker_exchange_assoc])
  actionAssocIso_hom_naturality {N₁ N₂} {d₁ d₂ d₃ d₄} f g h := Mod.hom_ext _ _ (by
    change (f.hom ▷ (d₁ ⊗ d₃) ≫ N₂.X ◁ (g ⊗ₘ h)) ≫ (α_ N₂.X d₂ d₄).inv =
      (α_ N₁.X d₁ d₃).inv ≫ (f.hom ▷ d₁ ≫ N₂.X ◁ g) ▷ d₃ ≫ (N₂.X ⊗ d₂) ◁ h
    rw [MonoidalCategory.tensorHom_def]
    monoidal)
  actionUnitIso_hom_naturality f := Mod.hom_ext _ _ (rightUnitor_naturality f.hom).symm
  actionHomRight_whiskerRight {d' d''} f d N := Mod.hom_ext _ _ (by
    change N.X ◁ (f ▷ d) = (α_ N.X d' d).inv ≫ (N.X ◁ f) ▷ d ≫ (α_ N.X d'' d).hom
    monoidal)
  whiskerRight_actionHomLeft d {d' d''} f N := Mod.hom_ext _ _ (by
    change N.X ◁ (d ◁ f) = (α_ N.X d d').inv ≫ (N.X ⊗ d) ◁ f ≫ (α_ N.X d d'').hom
    monoidal)
  actionHom_associator d₁ d₂ d₃ N := Mod.hom_ext _ _ (by
    change N.X ◁ (α_ d₁ d₂ d₃).hom ≫ (α_ N.X d₁ (d₂ ⊗ d₃)).inv ≫ (α_ (N.X ⊗ d₁) d₂ d₃).inv =
      (α_ N.X (d₁ ⊗ d₂) d₃).inv ≫ (α_ N.X d₁ d₂).inv ▷ d₃
    monoidal)
  actionHom_leftUnitor d N := Mod.hom_ext _ _ (by
    change N.X ◁ (λ_ d).hom = (α_ N.X (𝟙_ D) d).inv ≫ (ρ_ N.X).hom ▷ d
    monoidal)
  actionHom_rightUnitor d N := Mod.hom_ext _ _ (by
    change N.X ◁ (ρ_ d).hom = (α_ N.X d (𝟙_ D)).inv ≫ (ρ_ (N.X ⊗ d)).hom
    monoidal)

variable (D) (M : Type u₂) [Category.{v₂} M]

end Separable

end CategoryTheory
