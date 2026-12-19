/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:10:49 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeSecondComponents

/-! # Fullness of the dual action after change of base -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C B : Type*} [Category* C] [Category* B]
    [MonoidalCategory C] [MonoidalCategory B]
    {M N P : Type u} [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
    [MonoidalRightAction C M] [MonoidalLeftAction C N]
    (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k)
    (F : B ⥤ DualModuleCategory Cᴹᵒᵖ M k) [F.Monoidal]
local notation "J" => T.tensor.obj.toFunctor
local notation "H" => RightExactModuleFunctor C N N k
local notation "G" => RightExactModuleFunctor Cᴹᵒᵖ M M k
local notation "R" => T.secondEnd
local notation "S" => T.firstEnd
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {Y Z : RightExactModuleFunctor C N N k}
    (a : T.secondEnd.obj Y ⟶ T.secondEnd.obj Z)
local notation "U" => Y.obj.toFunctor
local notation "V" => Z.obj.toFunctor
variable (comm : letI := T.firstAction F
    ∀ (X : B) (p : P), (T.interchange F X Y).hom.app p ≫ a.app (X ⊙ₗ p) =
      X ⊴ₗ a.app p ≫ (T.interchange F X Z).hom.app p)

variable (m : M) (ff : (Prod.sectR m N ⋙ T.tensor.obj.toFunctor).FullyFaithful)
    (gen : letI := RestrictAction.action F M
      ∀ r : M, ∃ (X : B) (p : X ⊙ₗ m ⟶ r), Epi p)

def recover : (U) ⟶ (V) where
  app n := ff.preimage (T.component a m n)
  naturality := by
    intro n r f
    apply ff.map_injective
    rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,
      ff.map_preimage,ff.map_preimage]
    exact T.component_nat a (𝟙 m) f

include comm gen in
theorem recover_app (r : M) (n : N) :
    T.component a r n = (J).map (𝟙 r ×ₘ (T.recover a m ff).app n) :=
  T.component_generated F a comm m gen n _ (ff.map_preimage _).symm r

include comm gen in
theorem recover_comm : IsModuleNatTrans C (T.recover a m ff) := by
  intro x n
  let b := T.recover a m ff
  have e := T.component_balance a m x n
  rw [T.recover_app F a comm m ff gen,T.recover_app F a comm m ff gen] at e
  have d := T.tensor.obj.naturality (𝟙 m) (𝟙 x) (b.app n)
  simp only [MonoidalRightAction.id_actionHom,MonoidalRightAction.actionHomRight_id,
    id_actionHom] at d
  rw [← Category.assoc ((J).map (𝟙 (m ⊙ᵣ x) ×ₘ b.app n)),d,Category.assoc] at e
  have h := (cancel_epi (T.tensor.obj.balance m x ((U).obj n)).hom).mp e
  apply ff.map_injective
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
  exact h

include gen ff in
/-- A generating object on the first side and a fully faithful slice
on the second side suffice for fullness of the induced action. -/
theorem secondLift_full :
    letI := T.firstAction F
    (T.secondLift F).Full := by
  let := T.firstAction F
  constructor
  intro Y Z f
  let a : (R).obj Y ⟶ (R).obj Z := f.hom.hom
  have h : ∀ (X : B) (p : P), (T.interchange F X Y).hom.app p ≫ a.app (X ⊙ₗ p) =
      X ⊴ₗ a.app p ≫ (T.interchange F X Z).hom.app p := f.hom.comm
  let g : Y ⟶ Z := ⟨⟨T.recover a m ff,T.recover_comm F a h m ff gen⟩⟩
  refine ⟨g,?_⟩
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  change (R).map g = a
  apply T.ext_of_rightExact (T.second_rex Y) (T.second_rex Z)
  intro r n
  apply (cancel_mono (T.secondIso Z r n).hom).mp
  rw [second_map,← component_app,T.recover_app F a h m ff gen]

end CatLib.RelativeDeligneTensorProduct
