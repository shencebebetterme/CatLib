/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:08:28 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Power
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Reassociating the tensor power to the total interval

The comparison uses the functor tensorator at each step and the
unit constraint in degree zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]

open Functor.Monoidal Functor.LaxMonoidal
variable (F : C ⥤ D) [F.Monoidal] (n : ℕ)

/-- Move the next letter to the right of the coefficient and multiply images. -/
def reassociate : accumulate F n ⋙ withCoefficient F n ≅ withCoefficient F (n+1) :=
  NatIso.ofComponents (fun X =>
    let Y := (evaluated (𝟭 C) n).obj (fun i => X.2 i.succ)
    α_ X.1 (F.obj (X.2 0)) (F.obj Y) ≪≫ whiskerLeftIso X.1 (μIso F (X.2 0) Y)) (by
      intro X Y f
      let P := (evaluated (𝟭 C) n).obj (fun i => X.2 i.succ)
      let Q := (evaluated (𝟭 C) n).obj (fun i => Y.2 i.succ)
      let t : P ⟶ Q := (evaluated (𝟭 C) n).map
        (show (fun i => X.2 (Fin.succ i)) ⟶ (fun i => Y.2 (Fin.succ i)) from fun i => f.2 i.succ)
      change ((f.1 ⊗ₘ F.map (f.2 0)) ⊗ₘ F.map t) ≫
          (α_ Y.1 (F.obj (Y.2 0)) (F.obj Q)).hom ≫ Y.1 ◁ μ F (Y.2 0) Q =
        ((α_ X.1 (F.obj (X.2 0)) (F.obj P)).hom ≫ X.1 ◁ μ F (X.2 0) P) ≫
          (f.1 ⊗ₘ F.map (f.2 0 ⊗ₘ t))
      rw [associator_naturality_assoc, assoc, ← id_tensorHom, ← id_tensorHom,
        tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, comp_id, id_comp, μ_natural])

/-- The empty fold leaves the coefficient unchanged. -/
def emptyFold : fold F 0 ≅ withCoefficient F 0 :=
  NatIso.ofComponents (fun X => (ρ_ X.1).symm ≪≫ whiskerLeftIso X.1 (εIso F)) (by
    intro X Y f
    change f.1 ≫ (ρ_ Y.1).inv ≫ Y.1 ◁ ε F =
      ((ρ_ X.1).inv ≫ X.1 ◁ ε F) ≫ (f.1 ⊗ₘ F.map (𝟙 (𝟙_ C)))
    rw [F.map_id, tensorHom_id, rightUnitor_inv_naturality_assoc, assoc, whisker_exchange])

/-- Reassociate an arbitrary fold. -/
def foldIso : (n : ℕ) → fold F n ≅ withCoefficient F n
  | 0 => emptyFold F
  | n+1 =>
    CategoryTheory.Functor.isoWhiskerLeft (accumulate F n) (foldIso n) ≪≫ reassociate F n

/-- Collapse the first letter against the evaluated tail. -/
def startIso : start F n ⋙ withCoefficient F n ≅ evaluated F (n+1) :=
  NatIso.ofComponents (fun X =>
    μIso F (X 0) ((evaluated (𝟭 C) n).obj (fun i => X i.succ))) (by
      intro X Y f
      exact μ_natural F (f 0) ((evaluated (𝟭 C) n).map
        (show (fun i => X (Fin.succ i)) ⟶ (fun i => Y (Fin.succ i)) from fun i => f i.succ)))

/-- The left-associated product of images is naturally the image of the entire interval. -/
def powerIso : (n : ℕ) → power F n ≅ evaluated F n
  | 0 => NatIso.ofComponents (fun _ => εIso F) (by
    intro X Y f
    change 𝟙 _ ≫ ε F = ε F ≫ F.map (𝟙 (𝟙_ C))
    rw [F.map_id, id_comp, comp_id])
  | n+1 => CategoryTheory.Functor.isoWhiskerLeft (start F n) (foldIso F n) ≪≫ startIso F n

end CatLib.TensorNerve
