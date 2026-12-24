/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:00:14 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Read
public import CatLib.CategoryTheory.Homological.Bar.Interchange
public import CatLib.TensorCategory.Center.RelativeRigid
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Moving a right tensor factor across the relative centralizer

The projection map is adjoint to the unit whiskered by the factor.
Its invertibility follows by moving the dual through the adjunction.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}
variable [MonoidalCategory C] [F.Monoidal] [LeftRigidCategory C] [RightRigidCategory D]
  (p : HopfDouble.Relative F) (A V : RelativeCenter F)
local notation "G" => comonad p
local notation "T" => CatLib.Bar.power (Comonad.toFunctor (comonad p))

/-- The component of FGS (44) at one bar factor. -/
def rightMap : (G).obj (A ⊗ V) ⟶ (G).obj A ⊗ V :=
  (p.adjunction.homEquiv (A.1 ⊗ V.1) ((G).obj A ⊗ V)).symm (p.unit A.1 ▷ V.1)

@[reassoc]
theorem unit_rightMap :
    p.unit (A.1 ⊗ V.1) ≫ (rightMap p A V).f = p.unit A.1 ▷ V.1 :=
  (p.adjunction.homEquiv _ ((G).obj A ⊗ V)).apply_symm_apply _

instance rightMap_iso : IsIso (rightMap p A V) := by
  apply isIso_of_coyoneda_map_bijective
  intro N
  let e := (tensorRightHomEquiv ((G).obj A) V Vᘁ N).trans
    ((p.adjunction.homEquiv A.1 (N ⊗ Vᘁ)).trans
      ((tensorRightHomEquiv A.1 V.1 V.1ᘁ N.1).symm.trans
        (p.adjunction.homEquiv (A.1 ⊗ V.1) N).symm))
  suffices (fun f => rightMap p A V ≫ f) = e by rw [this]; exact e.bijective
  funext f
  apply (p.adjunction.homEquiv (A.1 ⊗ V.1) N).injective
  dsimp only [e, Equiv.trans_apply]
  erw [(p.adjunction.homEquiv (A.1 ⊗ V.1) N).apply_symm_apply]
  change p.unit (A.1 ⊗ V.1) ≫ (rightMap p A V).f ≫ f.f =
    (tensorRightHomEquiv A.1 V.1 V.1ᘁ N.1).symm (p.unit A.1 ≫
      tensorRightHomEquiv (p A.1).obj V.1 V.1ᘁ N.1 f.f)
  rw [← assoc, unit_rightMap, tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply]

theorem rightMap_natural {A B : RelativeCenter F} (f : A ⟶ B) :
    (G).map (f ▷ V) ≫ rightMap p B V = rightMap p A V ≫ (G).map f ▷ V := by
  apply (p.adjunction.homEquiv (A.1 ⊗ V.1) ((G).obj B ⊗ V)).injective
  change p.unit _ ≫ p.map (f.f ▷ V.1) ≫ (rightMap p B V).f =
    p.unit _ ≫ (rightMap p A V).f ≫ p.map f.f ▷ V.1
  erw [← assoc, p.unit_natural, assoc, unit_rightMap, unit_rightMap_assoc,
    ← comp_whiskerRight (p.unit A.1), p.unit_natural]
  exact (comp_whiskerRight f.f (p.unit B.1) V.1).symm

theorem rightMap_counit :
    rightMap p A V ≫ (G).ε.app A ▷ V = (G).ε.app (A ⊗ V) := by
  apply (p.adjunction.homEquiv (A.1 ⊗ V.1) (A ⊗ V)).injective
  change p.unit _ ≫ (rightMap p A V).f ≫ p.counit A ▷ V.1 =
    p.unit (A.1 ⊗ V.1) ≫ p.counit (A ⊗ V)
  erw [unit_rightMap_assoc, ← comp_whiskerRight, p.unit_counit, id_whiskerRight]
  exact (p.unit_counit (A ⊗ V)).symm

/-- Projection through an arbitrary number of counit factors. -/
def projectRight : CatLib.Bar.Interchange (G).ε (G).ε (tensorRight V) where
  iso := NatIso.ofComponents (fun X => asIso (rightMap p X V)) (fun f => rightMap_natural p V f)
  counit X := rightMap_counit p X V

end CatLib.DavydovYetter.Bar
