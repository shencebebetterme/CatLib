/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:57:23 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.GammaBasis

/-! # Evaluating a double-module bar cochain on the dual basis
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
local notation "A" => ReverseDual k H
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "V" => FiniteModuleRep.restrict k (ofAlgebra k H)
local notation "j" => ofReverse k H
local notation "res" => CategoryTheory.Functor.obj (V)
attribute [local instance] CatLib.Bar.monadAdditive CatLib.Bar.monadLinear
local notation "Ind" => inductionFunctor k H
local notation "G" => (V) ⋙ (Ind)
local notation "a" => inductionAdjunction k H
local notation "R" => CatLib.Bar.term (G)
local notation "d₀" => doubleTest k H
variable (X W : FiniteModuleRep k (reconstructed k H))

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)

theorem gamma_expand (n : ℕ) (f : R (n+1) X ⟶ W) (x : X.V) :
    gammaMap k H X W n f x = expandBasis k H b W.V n
      (fun w => f.hom.hom (barWord k H X (n+1) (Fin.cons (1 : A) w) x)) := by
  induction n generalizing X with
  | zero =>
    rw [gamma_zero, expandBasis, barWord_cons, barWord_empty, insertDual_one]
    rfl
  | succ n ih =>
    refine (pairing_basis k H (tensorPower H n W.V) b _).trans ?_
    rw [expandBasis]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gamma_contract, ih ((G).obj X) f (insertDual k H X (toConv (b.coord i)) x)]
    apply congrArg (fun z => b i ⊗ₜ[k] z)
    apply congrArg (expandBasis k H b W.V n)
    funext w
    rw [Fin.cons_snoc_eq_snoc_cons, barWord_snoc]
    rfl

/-- FGS (71) with the multiple sum indexed by all n-tuples. The first
factor of the bar word is the counit of H. -/
theorem gamma_basis (n : ℕ) (f : R (n+1) X ⟶ W) (x : X.V) :
    gammaMap k H X W n f x = ∑ u : Fin n → ι, basisTensor k H b W.V n u
      (f.hom.hom (barWord k H X (n+1)
        (Fin.cons (1 : A) (dualReverse k H b n u)) x)) := by
  rw [gamma_expand k H X W b, expandBasis_sum]

end CatLib.DavydovYetter.Hopf
