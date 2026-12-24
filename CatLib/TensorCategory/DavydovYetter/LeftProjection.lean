/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:01:05 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.RightProjection
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The left projection through the relative centralizer

The left analogue of the bar projection, FGS Remark 4.5.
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
variable [MonoidalCategory C] [F.Monoidal] [RigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F) (A V : RelativeCenter F)
local notation "G" => comonad p
local notation "T" => CatLib.Bar.power (Comonad.toFunctor (comonad p))

def leftMap : (G).obj (V ⊗ A) ⟶ V ⊗ (G).obj A :=
  (p.adjunction.homEquiv (V.1 ⊗ A.1) (V ⊗ (G).obj A)).symm (V.1 ◁ p.unit A.1)

@[reassoc]
theorem unit_leftMap :
    p.unit (V.1 ⊗ A.1) ≫ (leftMap p A V).f = V.1 ◁ p.unit A.1 :=
  (p.adjunction.homEquiv _ (V ⊗ (G).obj A)).apply_symm_apply _

instance leftMap_iso : IsIso (leftMap p A V) := by
  apply isIso_of_coyoneda_map_bijective
  intro N
  let e := (tensorLeftHomEquiv ((G).obj A) (ᘁV) V N).trans
    ((p.adjunction.homEquiv A.1 ((ᘁV) ⊗ N)).trans
      ((tensorLeftHomEquiv A.1 (ᘁV.1) V.1 N.1).symm.trans
        (p.adjunction.homEquiv (V.1 ⊗ A.1) N).symm))
  suffices (fun f => leftMap p A V ≫ f) = e by rw [this]; exact e.bijective
  funext f
  apply (p.adjunction.homEquiv (V.1 ⊗ A.1) N).injective
  dsimp only [e, Equiv.trans_apply]
  erw [(p.adjunction.homEquiv (V.1 ⊗ A.1) N).apply_symm_apply]
  change p.unit (V.1 ⊗ A.1) ≫ (leftMap p A V).f ≫ f.f =
    (tensorLeftHomEquiv A.1 (ᘁV.1) V.1 N.1).symm (p.unit A.1 ≫
      tensorLeftHomEquiv (p A.1).obj (ᘁV.1) V.1 N.1 f.f)
  rw [← assoc, unit_leftMap, tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply]

theorem leftMap_natural {A B : RelativeCenter F} (f : A ⟶ B) :
    (G).map (V ◁ f) ≫ leftMap p B V = leftMap p A V ≫ V ◁ (G).map f := by
  apply (p.adjunction.homEquiv (V.1 ⊗ A.1) (V ⊗ (G).obj B)).injective
  change p.unit _ ≫ p.map (V.1 ◁ f.f) ≫ (leftMap p B V).f =
    p.unit _ ≫ (leftMap p A V).f ≫ V.1 ◁ p.map f.f
  erw [← assoc, p.unit_natural, assoc, unit_leftMap, unit_leftMap_assoc,
    ← whiskerLeft_comp V.1 (p.unit A.1), p.unit_natural]
  exact (whiskerLeft_comp V.1 f.f (p.unit B.1)).symm

theorem leftMap_counit :
    leftMap p A V ≫ V ◁ (G).ε.app A = (G).ε.app (V ⊗ A) := by
  apply (p.adjunction.homEquiv (V.1 ⊗ A.1) (V ⊗ A)).injective
  change p.unit _ ≫ (leftMap p A V).f ≫ V.1 ◁ p.counit A =
    p.unit (V.1 ⊗ A.1) ≫ p.counit (V ⊗ A)
  erw [unit_leftMap_assoc, ← whiskerLeft_comp, p.unit_counit, whiskerLeft_id]
  exact (p.unit_counit (V ⊗ A)).symm

def projectLeft : CatLib.Bar.Interchange (G).ε (G).ε (tensorLeft V) where
  iso := NatIso.ofComponents (fun X => asIso (leftMap p X V)) (fun f => leftMap_natural p V f)
  counit X := leftMap_counit p X V

end CatLib.DavydovYetter.Bar
