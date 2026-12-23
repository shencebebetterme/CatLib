/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:50:15 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Coefficients

/-! # The inverse fusion map on a free generator -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Pair
open Bimonad MonadAlgebras
variable {T : Monad C} {Q : T.Algebra ⥤ T.Algebra}
local notation "U" => T.forget
local notation "F" => T.free
variable [IsBimonad T] [RightRigidCategory C] [RigidCategory T.Algebra]
set_option maxHeartbeats 550000
open Functor.OplaxMonoidal
variable (s : LeftAntipode T)

def seed (X Y : C) : T.obj X ⟶ T.obj (X ⊗ T.obj Y) ⊗ Yᘁ :=
  T.map ((ρ_ X).inv ≫ X ◁ η_ (T.obj Y) ((T.obj Y)ᘁ) ≫ (α_ _ _ _).inv) ≫
    δ T.toFunctor (X ⊗ T.obj Y) ((T.obj Y)ᘁ) ≫ _ ◁ s.app Y

omit [RigidCategory T.Algebra] in
theorem seed_fusion (X Y : C) :
    seed s X Y ≫ (leftOperator X (T.free.obj Y)).f ▷ (Yᘁ) =
      tensorRightHomEquiv (T.obj X) Y (Yᘁ) _ (T.obj X ◁ T.η.app Y) := by
  change _ ≫ (δ T.toFunctor X (T.obj Y) ≫ T.obj X ◁ T.μ.app Y) ▷ (Yᘁ) = _
  rw [seed,assoc,assoc,whisker_exchange,comp_whiskerRight,T.map_comp,T.map_comp,assoc,assoc,
    assoc (δ T.toFunctor X _ ▷ _),← associativity_inv_assoc,← δ_natural_right_assoc]
  have d : (α_ (T.obj X) (T.obj (T.obj Y)) (T.obj ((T.obj Y)ᘁ))).inv ≫
       (T.obj X ◁ T.μ.app Y) ▷ T.obj ((T.obj Y)ᘁ) ≫ (T.obj X ⊗ T.obj Y) ◁ s.app Y =
     T.obj X ◁ (T.μ.app Y ⊗ₘ s.app Y) ≫ (α_ _ _ _).inv := by
       rw [MonoidalCategory.tensorHom_def]
       monoidal
  rw [d,← whiskerLeft_comp_assoc,← whiskerLeft_comp_assoc,assoc (T.map _),s.coev,
    whiskerLeft_comp,assoc (T.obj X ◁ _),← right_unitality_assoc]
  simp only [tensorRightHomEquiv,Equiv.coe_fn_mk]
  monoidal

variable (P : Centralizer (cross Q))

theorem inv_fusion (X Y : C) :
    (P (T.obj X)).part.app Y ≫ (cross Q).obj Y ◁ (omega P X).inv =
      (tensorRightHomEquiv (T.obj X) Y (Yᘁ) _).symm (seed s X Y ≫
        (T.map ((base (P X)).part.app (T.free.obj Y)) ≫
          (rightOperator (Q.obj (T.free.obj Y)) (P X).obj).f) ▷ (Yᘁ)) := by
  apply (tensorRightHomEquiv _ Y (Yᘁ) _).injective
  erw [Equiv.apply_symm_apply]
  apply (cancel_mono (((cross Q).obj Y ◁ (omega P X).hom) ▷ (Yᘁ))).mp
  erw [← tensorRightHomEquiv_naturality,assoc,← whiskerLeft_comp,Iso.inv_hom_id,whiskerLeft_id,
    comp_id,assoc,← comp_whiskerRight,omega_spec,comp_whiskerRight,← assoc,seed_fusion,
    ← tensorRightHomEquiv_naturality,base_free]

end Pair
end CatLib.HopfDouble
