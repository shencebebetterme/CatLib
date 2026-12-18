/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:06:41 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.RMatrix.Twist
public import CatLib.CategoryTheory.Monoidal.Bimonad.Hopf
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-! # Ribbon twists and antipodes -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open MonadAlgebras
variable {T : Monad C} [IsBimonad T]

variable [RigidCategory C] (s : LeftAntipode T) (u : RightAntipode T)

/-- The dual algebra structures specified by the two antipodes. -/
@[instance_reducible]
def preferred : RigidCategory T.Algebra where
  rightDual M := @HasRightDual.mk _ _ _ M (Compatible.second M (s.compatible M))
    (@Compatible.lift C _ _ T _ M (Compatible.second M (s.compatible M))
      (RightRigidCategory.rightDual M.A).exact (s.compatible M))
  leftDual M := @HasLeftDual.mk _ _ _ M (Compatible.first M (u.compatible M))
    (@Compatible.lift C _ _ T _ (Compatible.first M (u.compatible M)) M
      (LeftRigidCategory.leftDual M.A).exact (u.compatible M))

namespace RMatrix
variable {r : RMatrix T}

/-- Equation (60). -/
def Twist.SelfDual (v : r.Twist) (p : LeftAntipode T) :=
  ∀ X, (v.θ.app X)ᘁ = v.θ.app ((T.obj X)ᘁ) ≫ p.app X

theorem selfDual_iff (v : r.Twist) : v.SelfDual s ↔ ∀ M : T.Algebra,
    (v.θ.app M.A ≫ M.a)ᘁ = v.θ.app (M.Aᘁ) ≫ s.action M := by
  constructor
  · intro h M
    rw [comp_rightAdjointMate,h,LeftAntipode.action]
    exact v.θ.naturality_assoc (M.aᘁ) _
  · intro h X
    have e := congrArg (fun f => f ≫ (T.η.app X)ᘁ) (h (T.free.obj X))
    change (v.θ.app (T.obj X) ≫ T.μ.app X)ᘁ ≫ (T.η.app X)ᘁ =
      (v.θ.app ((T.obj X)ᘁ) ≫ s.action (T.free.obj X)) ≫ (T.η.app X)ᘁ at e
    rw [Category.assoc] at e
    erw [s.recover X,← comp_rightAdjointMate,
      v.θ.naturality_assoc (T.η.app X),T.right_unit,Category.comp_id] at e
    exact e

/-- Theorem 8.13, self-duality part. -/
theorem ribbon_iff (v : r.Twist) :
    letI := preferred s u
    letI := r.braiding
    v.SelfDual s ↔ v.toAlgebra.IsRibbon := by
  let _ := preferred s u
  let _ := r.braiding
  rw [selfDual_iff]
  constructor
  · intro h M
    apply T.forget.map_injective
    exact h M
  · intro h M
    exact congrArg T.forget.map (h M)

/-- Corollary 8.8. -/
theorem antipodes (b : RMatrix T) : Nonempty (LeftAntipode T) ↔ Nonempty (RightAntipode T) := by
  let _ := b.braiding
  rw [LeftAntipode.iff_rigid,RightAntipode.iff_rigid]
  constructor
  · rintro ⟨d⟩
    exact ⟨BraidedCategory.leftRigidCategoryOfRightRigidCategory⟩
  · rintro ⟨d⟩
    exact ⟨BraidedCategory.rightRigidCategoryOfLeftRigidCategory⟩

end RMatrix
end CatLib.Bimonad
