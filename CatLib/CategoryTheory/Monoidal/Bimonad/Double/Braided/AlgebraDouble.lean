/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:14:02 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.DoubleModules

/-! # The braided category of right modules over the double of A -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
namespace Braided
open Bimonad
open scoped Centralizer HopfObj
variable [BraidedCategory C] [RigidCategory C] (p : Universal (𝟭 C) (𝟭 C))
  (A : C) [HopfObj A] [IsIso 𝒮[A]]
namespace Double

abbrev family := relative (T := (RightAlgebra.action A).T) (centralizer p A)

local notation "T₀" => Augmented.T (RightAlgebra.action A)

@[instance_reducible]
def rigidity : RigidCategory (T₀).Algebra :=
  ((hopf_iff _).mp ⟨(left_unary_iff _).mpr (RightAlgebra.fusion A).1,
    (right_unary_iff _).mpr (RightAlgebra.fusion A).2⟩).some

local instance : RigidCategory (T₀).Algebra := rigidity A
local notation "c₀" => RightAlgebra.action_central A
local notation "P₀" => family p A

abbrev carrier : C := (𝟙_ C ⊗ A) ⊗ (Aᘁ ⊗ p.obj)

def objectIso : carrier p A ≅ A ⊗ Aᘁ ⊗ p.obj :=
  (λ_ A) ▷ᵢ (Aᘁ ⊗ p.obj)

@[instance_reducible]
def algebra : HopfObj (carrier p A) := ((c₀).hopf (P₀)).choose

theorem invertible : IsIso (algebra p A).antipode :=
  ((c₀).hopf (P₀)).choose_spec.1

def modules : Augmented C := (c₀).realization (P₀)

theorem modules_eq : modules p A =
    @RightAlgebra.action C _ _ _ (carrier p A) (algebra p A).toBimonObj := by
  exact congrArg (@RightAlgebra.action C _ _ _ (carrier p A)) ((c₀).hopf (P₀)).choose_spec.2.symm

def iso : IsoCat (Center (T₀).Algebra) (modules p A).T.Algebra :=
  (c₀).iso (P₀)

def matrix : RMatrix (modules p A).T := (c₀).matrix (P₀)

instance monoidal : (iso p A).functor.Monoidal := (c₀).isoMonoidal (P₀)

@[instance_reducible]
def braided : letI := (matrix p A).braiding
              (iso p A).functor.Braided :=
  (c₀).braided (P₀)

theorem over : (iso p A).functor ⋙ (modules p A).T.forget =
    Center.forget (T₀).Algebra ⋙ (T₀).forget := (c₀).over (P₀)

end Double
end Braided
end CatLib.HopfDouble
