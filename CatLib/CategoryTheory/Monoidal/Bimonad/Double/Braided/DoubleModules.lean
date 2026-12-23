/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:13:10 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.TrivialCenter

/-! # Recovering the double as a quasitriangular Hopf algebra -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
namespace Augmented
open scoped HopfObj
variable (A : Augmented C)
variable [BraidedCategory C]
open Functor.OplaxMonoidal
variable (c : A.Central)
namespace Central
variable {A}
variable [RigidCategory C] [RigidCategory A.T.Algebra] (P : HopfDouble.Relative A.T.forget)
open scoped HopfDouble.Centralizer

@[instance_reducible]
def bialg : BimonObj (P.double.obj (𝟙_ C)) :=
  RightAlgebra.bimon (c.algebra P) (c.standard P)

theorem hopf : ∃ k : HopfObj (P.double.obj (𝟙_ C)), IsIso k.antipode ∧
    k.toBimonObj = c.bialg P :=
  RightAlgebra.hopf (c.algebra P) (c.standard P) (c.isHopf P)

def realization : Augmented C :=
  @RightAlgebra.action C _ _ _ (P.double.obj (𝟙_ C)) (c.bialg P)

def comparison : Comparison P.double (c.realization P).T := by
  let a := c.double P
  let p := c.double_regular P
  let h := (c.double_central P).mirror _
  let f := a.rightComparison p h
  refine ⟨f.i,?_,f.one⟩
  intro X Y
  have e := f.tensor X Y
  rw [Augmented.right_delta,← a.onRight_comul p h] at e
  let := c.bialg P
  change _ ≫ δ (RightAlgebra.action (P.double.obj (𝟙_ C))).T.toFunctor X Y = _
  rw [RightAlgebra.action_tensor]
  exact e

local notation "K" => Comparison.restrict (comparison c P)
local notation "J" => Functor.asIsomorphism (K)
local notation "R" => IsoCat.toEquivalence (J)

local instance forward : (R).functor.Monoidal := inferInstanceAs (K).Monoidal

def iso : IsoCat (Center A.T.Algebra) (c.realization P).T.Algebra :=
  P.centerIsomorphism.trans (J).symm

instance isoMonoidal : (c.iso P).functor.Monoidal :=
  letI := (R).inverseMonoidal
  inferInstanceAs (P.comparison ⋙ (R).inverse).Monoidal

theorem over : (c.iso P).functor ⋙ (c.realization P).T.forget =
    Center.forget A.T.Algebra ⋙ A.T.forget := by
  change (P.comparison ⋙ (J).inverse) ⋙ (J).functor ⋙ P.double.forget = _
  rw [Functor.assoc,← Functor.assoc (J).inverse,IsoCat.counit_eq,Functor.id_comp]
  rfl

def matrix : RMatrix (c.realization P).T :=
  letI : (c.iso P).toEquivalence.functor.Monoidal := c.isoMonoidal P
  RMatrix.ofBraiding (transported (c.iso P).toEquivalence)

@[instance_reducible]
def braided : letI := (c.matrix P).braiding
              (c.iso P).functor.Braided := by
  let := c.isoMonoidal P
  letI : (c.iso P).toEquivalence.functor.Monoidal := c.isoMonoidal P
  have h : (c.matrix P).braiding = transported (c.iso P).toEquivalence :=
    (RMatrix.classification (c.realization P).T).apply_symm_apply _
  rw [h]
  exact forward_braided (c.iso P).toEquivalence

end Central
end Augmented
end CatLib.Bimonad
