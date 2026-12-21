/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:38:07 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.ClosedAdjunction
public import CatLib.CategoryTheory.Linear.EilenbergWatts.Evaluation

/-! # Testing natural transformations between left adjoints at one object -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Fibre
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C D : Type*} [Category* C] [Category* D]
universe u

/-- Morphisms are detected by the action on generalized elements of shape P. -/
def Detects (P : C) : Prop :=
  ∀ {X Y : C} (f : X ⟶ Y), Function.Bijective (fun g : P ⟶ X => g ≫ f) → IsIso f

theorem Detects.test {P : C} (p : Detects P) {F G : C ⥤ D}
    [F.IsLeftAdjoint] [G.IsLeftAdjoint] (s : F ⟶ G) (h : IsIso (s.app P)) :
    IsIso s := by
  let a := CategoryTheory.Adjunction.ofIsLeftAdjoint G
  let b := CategoryTheory.Adjunction.ofIsLeftAdjoint F
  suffices IsIso (conjugateEquiv a b s) from conjugateEquiv_of_iso a b s
  suffices ∀ Y, IsIso ((conjugateEquiv a b s).app Y) from NatIso.isIso_of_isIso_app _
  intro Y
  apply p
  let i := (a.homEquiv P Y).symm.trans
    ((Iso.homCongr (asIso (s.app P)).symm (Iso.refl Y)).trans (b.homEquiv P Y))
  suffices (fun g : P ⟶ _ => g ≫ (conjugateEquiv a b s).app Y) = i by
    rw [this]
    exact i.bijective
  funext g
  apply (b.homEquiv P Y).symm.injective
  dsimp only [i,Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  change _ = s.app P ≫ (a.homEquiv P Y).symm g ≫ 𝟙 _
  erw [comp_id]
  erw [CategoryTheory.Adjunction.homEquiv_counit,CategoryTheory.Adjunction.homEquiv_counit,
    F.map_comp,assoc,conjugateEquiv_counit,s.naturality_assoc]

open ModuleEilenbergWatts in
theorem regular_detects (A : Type u) [Ring A] : Detects (regular A) := by
  intro X Y f h
  let i := (elementEquiv X).toEquiv.trans ((Equiv.ofBijective _ h).trans
    (elementEquiv Y).symm.toEquiv)
  have z : Function.Bijective f.hom := by
    have eq : (⇑f.hom) = i := by
      funext x
      change f.hom x = f.hom ((1 : A) • x)
      rw [one_smul]
    rw [eq]
    exact i.bijective
  exact (LinearEquiv.toModuleIso (LinearEquiv.ofBijective f.hom z)).isIso_hom

end CatLib.Bimonad.Fibre
