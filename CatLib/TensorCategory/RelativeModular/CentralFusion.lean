/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:17:52 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.CentralBialgebra
public import CatLib.TensorCategory.RelativeModular.GaloisMap

/-! # Fusion for a central Hopf algebra -/

@[expose] public section
noncomputable section
namespace CatLib.CentralHopf
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C]

variable {H : C} [MonObj H] [ComonObj H] (r : Bialgebra H)

theorem Bialgebra.split_cross (X Y : C) :
    r.split X Y ≫ (X ⊗ H) ◁ (r.s Y).hom =
      (α_ X Y H).hom ≫ X ◁ ((r.s Y).hom ≫ Δ[H] ▷ Y) ≫
        X ◁ (α_ H H Y).hom ≫ (α_ X H _).inv := by
  rw [← r.comul]
  unfold Central.split cross twice
  monoidal

theorem Bialgebra.fusion_cross (X Y : C) :
    r.split (X ⊗ H) Y ≫ ((α_ X H H).hom ≫ X ◁ μ[H]) ▷ (Y ⊗ H) ≫
        (X ⊗ H) ◁ (r.s Y).hom =
      (α_ (X ⊗ H) Y H).hom ≫ (X ⊗ H) ◁ (r.s Y).hom ≫
        (α_ (X ⊗ H) H Y).inv ≫ (α_ X H H).hom ▷ Y ≫ (X ◁ step (𝟙 H)) ▷ Y ≫
        (α_ X H H).inv ▷ Y ≫ (α_ (X ⊗ H) H Y).hom := by
  rw [← whisker_exchange,← assoc,r.split_cross]
  unfold step act
  rw [whiskerLeft_id,id_comp]
  monoidal

theorem Bialgebra.fusion (S : H ⟶ H)
    (l : Δ[H] ≫ S ▷ H ≫ μ[H] = ε[H] ≫ η[H])
    (q : Δ[H] ≫ H ◁ S ≫ μ[H] = ε[H] ≫ η[H]) :
    letI := r.bimonad
    Bimonad.RightFusionInvertible (rightModuleMonad H) := by
  intro X Y
  have := step_iso S l q
  let g := (X ⊗ H) ◁ (r.s Y).hom
  have : IsIso g := by unfold g; infer_instance
  change IsIso (r.split (X ⊗ H) Y ≫ ((α_ X H H).hom ≫ X ◁ μ[H]) ▷ (Y ⊗ H))
  have : IsIso ((r.split (X ⊗ H) Y ≫ ((α_ X H H).hom ≫ X ◁ μ[H]) ▷ (Y ⊗ H)) ≫ g) := by
    unfold g
    rw [assoc,r.fusion_cross]
    infer_instance
  exact IsIso.of_isIso_comp_right _ g

end CatLib.CentralHopf
