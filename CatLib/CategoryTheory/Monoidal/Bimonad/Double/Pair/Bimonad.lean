/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:44:20 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Law

/-! # Opmonoidality of the pair distributive law -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Pair
open Bimonad MonadAlgebras
variable {T : Monad C} {Q : Monad T.Algebra}
local notation "U" => T.forget
local notation "F" => T.free
variable [IsBimonad T] [RightRigidCategory C] [RigidCategory T.Algebra]
set_option maxHeartbeats 550000
variable (P : Centralizer (cross Q.toFunctor))
local notation "p₀" => lifted P
local notation "H" => Cross.product T Q
variable [IsBimonad Q]
open Functor.OplaxMonoidal

omit [RightRigidCategory C] [RigidCategory T.Algebra] in
theorem cross_tensor (X Y : C) :
    δ (cross Q.toFunctor) X Y = δ (H).toFunctor X Y := by
  change _ = δ ((T.free ⋙ Q.free) ⋙ Q.forget ⋙ T.forget) X Y
  simp only [cross,comp_δ,Functor.comp_map,Monad.forget_map,Monad.Algebra.comp_f,assoc]
  erw [id_comp]
  rfl

omit [RightRigidCategory C] [RigidCategory T.Algebra] in
theorem cross_one :
    η (cross Q.toFunctor) = η (H).toFunctor := by
  change _ = η ((T.free ⋙ Q.free) ⋙ Q.forget ⋙ T.forget)
  simp only [cross,comp_η,Functor.comp_map,Monad.forget_map,Monad.Algebra.comp_f,assoc]
  erw [id_comp]
  rfl

@[instance_reducible]
def useOplax {S : Monad C} [h : IsBimonad S] (d : S.toFunctor.OplaxMonoidal)
    (e : d = h.toOplaxMonoidal) : IsBimonad S := by
  refine @IsBimonad.mk _ _ _ S d ?_ ?_ ?_ ?_ <;> subst d
  · exact h.unit_tensor
  · exact h.unit_one
  · exact h.mul_tensor
  · exact h.mul_one

@[instance_reducible]
def crossBimonad : IsBimonad (Cross.product T Q) :=
  useOplax (inferInstanceAs (cross Q.toFunctor).OplaxMonoidal)
    (Functor.OplaxMonoidal.ext (cross_one (Q := Q)) (funext fun X => funext (cross_tensor X)))

@[instance_reducible]
def bimonad : IsBimonad P.oplaxMonad := by
  letI := crossBimonad (Q := Q)
  exact Centralizer.bimonad (T := H) P

attribute [local instance] bimonad

theorem law_one :
    (law P).cell.app (𝟙_ C) ≫ η (T.toFunctor ⋙ P.oplaxMonad.toFunctor) =
      η (P.oplaxMonad.toFunctor ⋙ T.toFunctor) := by
  have h := ((lifted P).counit).h
  rw [lifted_counit] at h
  rw [comp_η,comp_η]
  erw [recover_assoc P (𝟙_ T.Algebra)]
  exact h.symm

theorem law_tensor (X Y : C) :
    (law P).cell.app (X ⊗ Y) ≫ δ (T.toFunctor ⋙ P.oplaxMonad.toFunctor) X Y =
      δ (P.oplaxMonad.toFunctor ⋙ T.toFunctor) X Y ≫
        ((law P).cell.app X ⊗ₘ (law P).cell.app Y) := by
  rw [comp_δ,comp_δ,assoc]
  symm
  apply opmonoidal_of_linear (Z := P.oplaxMonad) (law P).toLifting
  intro M N
  have h := ((lifted P).delta M N).h
  rw [lifted_delta] at h
  erw [recover P M,recover P N,recover_assoc P (M ⊗ N)]
  exact h

end Pair
end CatLib.HopfDouble
