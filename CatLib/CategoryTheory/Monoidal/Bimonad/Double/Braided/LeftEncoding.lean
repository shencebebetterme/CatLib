/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:40:50 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Encoding
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.SwitchCenter

/-! # The R-matrix on left modules, with both antipodes and the output crossing -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble.Braided.Coefficient
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
open Bimonad
variable [BraidedCategory C] [RigidCategory C] (p : Universal (𝟭 C) (𝟭 C))
variable {A : C}
local notation "H" => Universal.obj p

omit [RigidCategory C] in
@[reassoc]
theorem reverse_input (X Y : C) (r : H ⊗ H ⟶ A ⊗ A) :
    (β_ Y X).inv ≫ (p.part.app Y ⊗ₘ p.part.app X) ≫ tensorμ Y H X H ≫
      ((β_ Y X).hom ⊗ₘ r) =
    (p.part.app X ⊗ₘ p.part.app Y) ≫ tensorδ X Y H H ≫
      (X ⊗ Y) ◁ ((β_ H H).inv ≫ r) := by
  have e : (β_ Y X).inv ≫ (p.part.app Y ⊗ₘ p.part.app X) =
      (p.part.app X ⊗ₘ p.part.app Y) ≫ (β_ (Y ⊗ H) (X ⊗ H)).inv :=
    (braiding_inv_naturality _ _).symm
  rw [← assoc,e,assoc]
  apply congrArg (_ ≫ ·)
  rw [Iso.inv_comp_eq,Switch.interchange,assoc,assoc,tensorμ_tensorδ_assoc,
    ← id_tensorHom,tensorHom_comp_tensorHom,comp_id,← assoc (β_ H H).hom,
    Iso.hom_inv_id,id_comp]

open scoped HopfObj
variable [HopfObj A] [IsIso 𝒮[A]]
local notation "R" => Augmented.T (RightAlgebra.action A)
local notation "L" => Augmented.T (CentralBialg.realize (CentralBialg.ofBraided A))

open MonoidalOpposite Functor.LaxMonoidal

omit [RigidCategory C] in
theorem switch_crossing (r : RMatrix (R)) (M N : (L).Algebra) :
    ((Switch.leftBraiding A r.braiding).braiding M N).hom.f =
      (β_ N.A M.A).inv ≫
        (r.braiding.braiding ((Switch.direct A).obj N) ((Switch.direct A).obj M)).hom.f ≫
          (β_ M.A N.A).hom := by
  let := r.braiding
  let := Switch.leftBraiding A r.braiding
  let := Switch.braided A r.braiding
  rw [Iso.eq_inv_comp]
  exact congrArg Monad.Algebra.Hom.f
    (Functor.LaxBraided.braided (F := Switch.functor A) (mop N) (mop M))

theorem left_crossing (r : RMatrix (R)) (M N : (L).Algebra) :
    ((Switch.leftBraiding A r.braiding).braiding M N).hom.f =
      (p.part.app M.A ⊗ₘ p.part.app N.A) ≫ tensorδ M.A N.A H H ≫
        (M.A ⊗ N.A) ◁ ((β_ H H).inv ≫ matrix p r) ≫ tensorμ M.A N.A A A ≫
          ((Switch.turn A M.A ≫ M.a) ⊗ₘ (Switch.turn A N.A ≫ N.a)) ≫
            (β_ M.A N.A).hom := by
  rw [switch_crossing,right_crossing p]
  change (β_ N.A M.A).inv ≫ (decode p (matrix p r) N.A M.A ≫ _) ≫ _ = _
  simp only [decode,assoc]
  rw [reverse_input_assoc]
  rfl

end CatLib.HopfDouble.Braided.Coefficient
