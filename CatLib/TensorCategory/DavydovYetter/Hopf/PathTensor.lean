/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:06:54 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.GammaFormula
public import CatLib.TensorCategory.DavydovYetter.Hopf.RegularProduct
public import CatLib.CategoryTheory.Homological.Relative.PathCycle

/-! # The tensor formula from a string of allowable double-module extensions

The procedure in FGS §5.4 uses only the bar comparison for each
short exact sequence. The factors may have arbitrary double modules
as intermediate terms.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
local notation "V" => FiniteModuleRep.restrict k (ofAlgebra k H)
attribute [local instance] CatLib.Bar.monadAdditive CatLib.Bar.monadLinear
local notation "a" => inductionAdjunction k H
local notation "d₀" => doubleTest k H
variable (X W : FiniteModuleRep k (reconstructed k H))
variable (n : ℕ)

/-- FGS (72) with compatible choices at each splice. -/
def pathTensor (S : ExtensionPath (V) W X n) : X.V →ₗ[k] tensorPower H (n+1) W.V :=
  gammaMap k H X W (n+1) (S.factorCycle (a) k).val

/-- Only the values on words starting with the counit are needed. -/
theorem pathTensor_one (S : RelativeExtension (V) W X)
    {ι : Type*} [Fintype ι] (basis : Module.Basis ι k H) (x : X.V) :
    pathTensor k H X W 0 (.one S) x = ∑ i, (show tensorPower H 1 W.V from
      basis i ⊗ₜ[k] ((ExtensionPath.one S).factorCycle (a) k).val.hom.hom
        (barWord k H X 2 (Fin.cons (1 : ReverseDual k H)
          (Fin.snoc Fin.elim0 (toConv (basis.coord i)))) x)) := by
  refine (gamma_expand k H X W basis 1 ((ExtensionPath.one S).factorCycle (a) k).val x).trans ?_
  rw [expandBasis]
  rfl

/-- FGS (73), iterated using (68). -/
theorem pathTensor_snoc (Y : FiniteModuleRep k (reconstructed k H))
    (S : ExtensionPath (V) W Y n) (T : RelativeExtension (V) Y X) :
    pathTensor k H X W (n+1) (S.snoc T) = (-1 : ℤ)^(n+1) •
      ((pathTensor k H Y W n S).lTensor H ∘ₗ pathTensor k H X Y 0 (.one T)) := by
  rw [pathTensor, ExtensionPath.factorCycle_snoc]
  have h := (d₀).signed (n+1) 1 X Y W (S.factorCycle (a) k).val
    (T.seq.extensionCycle (a) k).val
  rw [Nat.mul_one] at h
  exact h

end CatLib.DavydovYetter.Hopf
