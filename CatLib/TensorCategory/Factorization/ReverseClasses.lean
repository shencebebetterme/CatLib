/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:10:52 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ReverseComparison
public import CatLib.TensorCategory.Factorization.ReverseExistence

/-! # Basak–Gelaki's reverse map on equivalence classes -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open scoped MonoidalRightAction
open Functor.LeftLinear Functor.LaxLeftLinear
open RelativeSequence.ExteriorRight
attribute [local instance] reverseAbelian
set_option backward.isDefEq.respectTransparency false
open RelativeSequence IdentityLineator
variable {k : Type v} [Field k] {A C M Q : Type*} {W : Type (v+1)}
    [Category.{v} A] [Category.{v} C] [Category.{v} M]
    [Category.{v} Q] [Category.{v} W]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C] [FiniteTensorCategory k Q]
    [Abelian M] [Linear k M] [Abelian W] [Linear k W]
    [MonoidalLeftAction A M]
    (X : Diagram k C A) (c : DualModel k C C Q)
    (S : DeligneTensorProduct.{v,v+1} k Q M W)
set_option quotPrecheck false
local notation "J" => slice S
local notation "K" => firstFactor c ⋙ X.second

variable [IsAlgClosed k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k W]
    [LinearModuleCategory A M k]
    {D : Type*} [Category.{v} D] [FiniteTensorCategory k D] (a : DualModel k A M D)

local notation "Z₀" => rightAction S
local notation "L₀" => a.equiv.functor

omit [IsAlgClosed k] in
theorem Diagram.equivalent_refl : X.Equivalent X :=
  ⟨𝟭 X.middle,inferInstance,inferInstance,inferInstance,Functor.rightUnitor _,
    Functor.rightUnitor _,inferInstance,inferInstance⟩

omit [FiniteAbelianCategory k M] in
theorem Diagram.IsReverse.compare {X Y : Diagram k C A}
    {Z Z' : letI := a.evalAction; Extension D S}
    (h : X.Equivalent Y) (r : X.IsReverse c S a Z) (r' : Y.IsReverse c S a Z') :
    letI := a.evalAction
    Z'.Equivalent Z := by
  obtain ⟨x,hx⟩ := r
  obtain ⟨y,hy⟩ := r'
  exact Induced.Represents.compare a x y h hx hy

variable (ta : TransitiveAction A M) (nz : ∃ m : M, ¬ IsZero m)

/-- Basak–Gelaki 5.1(2). The reverse construction on factorization
classes, with the prescribed evaluation action of D on M. -/
def beta : letI := a.evalAction; ExFac k C A → ExtensionClasses D S := by
  letI := a.evalAction
  exact Quot.lift (fun X => Quot.mk Extension.Equivalent (Diagram.exists_reverse X c S a ta nz).choose)
    (fun X Y h => (Quot.sound (Diagram.IsReverse.compare c S a h
      (X.exists_reverse c S a ta nz).choose_spec
      (Y.exists_reverse c S a ta nz).choose_spec)).symm)

include ta nz in
/-- Every presentation, including any choice of the middle dual, gives
the same marked extension class. -/
theorem beta_eq {Z : letI := a.evalAction; Extension D S} (h : X.IsReverse c S a Z) :
    letI := a.evalAction
    beta c S a ta nz (Quot.mk Diagram.Equivalent X) = Quot.mk Extension.Equivalent Z := by
  let := a.evalAction
  exact Quot.sound (Diagram.IsReverse.compare c S a X.equivalent_refl h
    (X.exists_reverse c S a ta nz).choose_spec)

/-- The reverse map under the original exactness and indecomposability
hypotheses on M. -/
def betaM (ex : IsExactModuleAction A M) (ind : IsIndecomposableModuleCategory k A M)
    (m : ∃ x : M, ¬ IsZero x) :
    letI := a.evalAction
    ExFac k C A → ExtensionClasses D S :=
  beta c S a (ind.transitive k ex) m

end CatLib.FiniteFactorization
