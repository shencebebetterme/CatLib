/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:09:04 +08:00
-/
module

public import CatLib.FusionCategory.Center.BimoduleTranslation

/-! # Maps out of central translations -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.translation
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1000000
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {A : Mon C} (Z : Center C) (M : Bimod A A)

def Central (z : Z.1 ⟶ M.X) : Prop :=
  z ▷ A.X ≫ M.actRight = (Z.2.β A.X).hom ≫ A.X ◁ z ≫ M.actLeft

private abbrev freeMaps :=
  (rightModuleMonad A.X).adj.homEquiv Z.1 (Bimodule.right M)

private theorem left_iff (z : Z.1 ⟶ M.X) :
    (translation k A Z).actLeft ≫ (z ▷ A.X ≫ M.actRight) =
      A.X ◁ (z ▷ A.X ≫ M.actRight) ≫ M.actLeft ↔ Central k Z M z := by
  change ((((α_ A.X Z.1 A.X).inv ≫ ((Z.2.β A.X).inv ⊗ₘ 𝟙 A.X)) ≫
    (α_ Z.1 A.X A.X).hom) ≫ (𝟙 _ ⊗ₘ μ[A.X])) ≫ _ = _ ↔ _
  rw [id_tensorHom, tensorHom_id, ← cancel_epi (α_ A.X Z.1 A.X).hom,
    ← cancel_epi ((Z.2.β A.X).hom ▷ A.X)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
    Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  have a : ((α_ Z.1 A.X A.X).hom ≫ Z.1 ◁ μ[A.X]) ≫ z ▷ A.X ≫ M.actRight =
      (z ▷ A.X ≫ M.actRight) ▷ A.X ≫ M.actRight := by
    have u := ((freeMaps k Z M).symm z).h.symm
    rw [freeMaps, Monad.adj, Adjunction.mkOfHomEquiv_homEquiv] at u
    exact u
  rw [← Category.assoc, a, whiskerLeft_comp, Category.assoc (A.X ◁ z ▷ A.X), ← associator_naturality_middle_assoc,
    ← M.middle_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  rw [Category.assoc (Z.2.β A.X).hom, Central]
  constructor
  · intro eq
    let d := (rightModuleMonad A.X).adj.homEquiv (Z.1 ⊗ A.X) (Bimodule.right M)
    refine @Equiv.injective _ _ d.symm (z ▷ A.X ≫ M.actRight)
      ((Z.2.β A.X).hom ≫ A.X ◁ z ≫ M.actLeft) ?_
    unfold d
    rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv]
    exact Monad.Algebra.Hom.ext eq
  · intro eq
    rw [show z ▷ _ ≫ _ = _ from eq]

variable [Preadditive (Bimod A A)] [Linear k (Bimod A A)]
    [(Bimod.forget A (B := A)).Additive] [(Bimod.forget A (B := A)).Linear k]

/-- Restriction along the free right module unit. -/
def restrict : (translation k A Z ⟶ M) →ₗ[k] (Z.1 ⟶ M.X) :=
  (Linear.leftComp k M.X ((rightModuleMonad A.X).η.app Z.1)).comp
    ((Bimod.forget A (B := A)).mapLinearMap k)

private theorem extend_restrict (f : translation k A Z ⟶ M) :
    restrict k Z M f ▷ A.X ≫ M.actRight = f.hom := by
  let e := freeMaps k Z M
  have u := congrArg Monad.Algebra.Hom.f (e.symm_apply_apply ⟨f.hom, f.right_act_hom.symm⟩)
  unfold e freeMaps at u
  rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv] at u
  exact u

theorem restrict_injective : Function.Injective (restrict k Z M) := by
  intro f g eq
  apply Bimod.Hom.ext
  rw [← extend_restrict k Z M f, eq, extend_restrict]

theorem range_restrict (z : Z.1 ⟶ M.X) :
    z ∈ LinearMap.range (restrict k Z M) ↔ Central k Z M z := by
  let e := freeMaps k Z M
  rw [← left_iff k Z M]
  constructor
  · rintro ⟨f,rfl⟩
    rw [extend_restrict]
    exact f.left_act_hom
  · intro eq
    have u := e.apply_symm_apply z
    have v := (e.symm z).h.symm
    unfold e freeMaps at u v
    rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv] at u v
    exact ⟨⟨_, eq, v⟩, u⟩

end CatLib.FusionCenter.translation
