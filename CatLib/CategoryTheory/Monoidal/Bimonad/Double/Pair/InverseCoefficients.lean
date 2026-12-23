/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:51:50 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.InverseFusion

/-! # Two evaluations and the inverse exchange on the coend -/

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

omit [RightRigidCategory C] [RigidCategory T.Algebra] [IsBimonad T] in
def cup (V W : C) [HasRightDual V] : W ⟶ V ⊗ (Vᘁ ⊗ W) :=
  (λ_ _).inv ≫ η_ V (Vᘁ) ▷ W ≫ (α_ _ _ _).hom

omit [RightRigidCategory C] [RigidCategory T.Algebra] in
theorem distribute_cup {V W Z : C} [HasRightDual V] {M : T.Algebra}
    (p : W ⟶ V ⊗ Z) (b : V ⟶ M.A) :
    T.map (p ≫ b ▷ Z) ≫ (rightOperator M Z).f =
      T.map (cup V W) ≫ δ T.toFunctor V (Vᘁ ⊗ W) ≫
      ((T.map b ≫ M.a) ⊗ₘ T.map ((tensorLeftHomEquiv W V (Vᘁ) Z).symm p)) := by
  let i := (tensorLeftHomEquiv W V (Vᘁ) Z).symm p
  have d : cup V W ≫ V ◁ i = p := by
    have t := (tensorLeftHomEquiv W V (Vᘁ) Z).apply_symm_apply p
    simpa only [cup,i,tensorLeftHomEquiv,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,assoc] using t
  have e : p ≫ b ▷ Z = cup V W ≫ (b ⊗ₘ i) := by rw [MonoidalCategory.tensorHom_def',← assoc,d]
  change T.map _ ≫ δ T.toFunctor M.A Z ≫ M.a ▷ T.obj Z = _
  rw [e,T.map_comp,assoc,← δ_natural_assoc,tensorHom_comp_whiskerRight]

variable (Q) in
/-- The two cups in Proposition 7.8, split by the iterated opmonoidal structure. -/
def E (X Y : C) :
    T.obj X ⟶ ((cross Q).obj Y ⊗
      T.obj ((((cross Q).obj (T.obj Y))ᘁ) ⊗ (X ⊗ T.obj Y))) ⊗ Yᘁ :=
  seed s X Y ≫
    (T.map (cup ((cross Q).obj (T.obj Y)) (X ⊗ T.obj Y)) ≫
     δ T.toFunctor _ _ ≫ (T.map (Q.map (action (T.free.obj Y))).f ≫
       (Q.obj (T.free.obj Y)).a) ▷ _) ▷ (Yᘁ)

variable (P : Centralizer (cross Q))

theorem inverse_coefficient (X Y : C) :
    (P (T.obj X)).part.coeff Y ≫ (omega P X).inv =
    (tensorLeftHomEquiv (T.obj X ⊗ Y) ((cross Q).obj Y) _ _).symm
      ((tensorRightHomEquiv (T.obj X) Y (Yᘁ) _).symm
        (E Q s X Y ≫ ((cross Q).obj Y ◁ T.map ((P X).part.coeff (T.obj Y))) ▷ (Yᘁ))) := by
  rw [Family.coeff,← uncurry_post,inv_fusion s]
  have e := distribute_cup (T := T) (M := Q.obj (T.free.obj Y))
    ((P X).part.app (T.obj Y)) (Q.map (action (T.free.obj Y))).f
  erw [e,MonoidalCategory.tensorHom_def,E]
  simp only [comp_whiskerRight,assoc]
  rfl

omit [IsBimonad T] [RigidCategory T.Algebra] in
theorem coefficient_ext {X N : C} {f g : (P X).obj ⟶ N}
    (h : ∀ Y, (P X).part.coeff Y ≫ f = (P X).part.coeff Y ≫ g) : f = g := by
  apply (P X).hom_ext
  intro Y
  apply (tensorLeftHomEquiv _ ((cross Q).obj Y) (((cross Q).obj Y)ᘁ) _).symm.injective
  change ((P X).part.post f).coeff Y = ((P X).part.post g).coeff Y
  rw [Family.post_coeff,Family.post_coeff,h]

theorem mapped_coefficient_ext {X N : C} {f g : T.obj (P X).obj ⟶ N}
    (h : ∀ Y, T.map ((P X).part.coeff Y) ≫ f = T.map ((P X).part.coeff Y) ≫ g) : f = g := by
  let a := (adjointData T).2
  apply (a.homEquiv _ _).injective
  apply coefficient_ext P
  intro Y
  erw [← a.homEquiv_naturality_left,← a.homEquiv_naturality_left,h]

theorem omega_id (R : Centralizer T.toFunctor) (X : C) :
    omega (Q := 𝟭 T.Algebra) R X = (relative R).omega X := by
  apply Iso.ext
  apply (relative R).image_ext
  intro M
  exact (omega_spec (Q := 𝟭 T.Algebra) R X M).trans ((relative R).omega_spec X M).symm

end Pair
end CatLib.HopfDouble
