/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:02:40 +08:00
-/
module

public import CatLib.TensorCategory.Module.TraceForm.Module

/-! # Self-adjointness of averaging for rectangular trace pairings -/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing
open CategoryTheory Limits MonoidalCategory MonObj FusionCenter RightModules
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {p : PivotalStructure C} {A : C} [MonObj A] (h : Nondegenerate p A)
  {M N K : RightModules A}

def averageHom (M N : RightModules A) (f : M.A ⟶ N.A) : M ⟶ N :=
  ((separation h).freeRetract M).i ≫ (rightModuleMonad A).free.map f ≫
    ((separation h).freeRetract N).r

theorem averageHom_apply (f : M.A ⟶ N.A) :
    (averageHom h M N f).f = lift h M ≫ f ▷ A ≫ N.a := rfl

theorem averageHom_post (f : M.A ⟶ N.A) (g : N ⟶ K) :
    averageHom h M K (f ≫ g.f) = averageHom h M N f ≫ g := by
  apply Monad.Algebra.Hom.ext
  have w : g.f ▷ A ≫ K.a = N.a ≫ g.f := g.h
  change lift h M ≫ (f ≫ g.f) ▷ A ≫ K.a = (lift h M ≫ f ▷ A ≫ N.a) ≫ g.f
  rw [comp_whiskerRight,Category.assoc,w,Category.assoc,Category.assoc]

theorem averageHom_pre (f : M ⟶ N) (g : N.A ⟶ K.A) :
    averageHom h M K (f.f ≫ g) = f ≫ averageHom h N K g := by
  apply Monad.Algebra.Hom.ext
  have w : f.f ≫ lift h N = lift h M ≫ f.f ▷ A := (separation h).liftMap_naturality M f
  change lift h M ≫ (f.f ≫ g) ▷ A ≫ K.a = f.f ≫ lift h N ≫ g ▷ A ≫ K.a
  rw [comp_whiskerRight,Category.assoc,← Category.assoc f.f,w,Category.assoc]

theorem averageHom_fixed (f : M ⟶ N) : averageHom h M N f.f = f := by
  have w : averageHom h M M (𝟙 M.A) = 𝟙 M := by
    unfold averageHom
    rw [(rightModuleMonad A).free.map_id,Category.id_comp,Retract.retract]
  simpa only [Category.id_comp,w] using averageHom_post h (M := M) (𝟙 M.A) f

theorem averageHom_adjoint (M N : RightModules A) (f : M.A ⟶ N.A) (g : N.A ⟶ M.A) :
    p.leftTrace ((averageHom h M N f).f ≫ g) = p.leftTrace (f ≫ (averageHom h N M g).f) := by
  have tr (x : M.A ⟶ M.A) : p.leftTrace x = p.leftTrace (averageHom h M M x).f :=
    (project_trace h M x).symm
  rw [tr,tr (f ≫ _),averageHom_pre h (K := M),averageHom_post h]

end CatLib.FrobeniusPairing
