/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:57:51 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.GammaFormula

/-! # Comparison of the double bar resolution and natural cochains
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
local notation "X₀" => RelativeCenter (𝟭 (FiniteModuleRep k H))
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "V" => FiniteModuleRep.restrict k (ofAlgebra k H)
local notation "Y" => Bar.centralPush (forgetFinite k H)
local notation "F" => CategoryTheory.Equivalence.functor (doubleEquivalence k H)
local notation "res" => CategoryTheory.Functor.obj (V)
attribute [local instance] CatLib.Bar.monadAdditive CatLib.Bar.monadLinear
local notation "Ind" => inductionFunctor k H
local notation "G" => (V) ⋙ (Ind)
local notation "a" => inductionAdjunction k H
local notation "R" => CatLib.Bar.term (G)
local notation "d₀" => doubleTest k H
local notation "t₀" => identityTest k H
local notation "D₀" => CategoryTheory.Functor.obj (F)
local notation "b" => fun n X W => gammaMap k H (D₀ X) (D₀ W) n
local notation "c₀" => Bar.comparison k (T)
variable (X W : RelativeCenter (𝟭 (FiniteModuleRep k H)))

/-- From the natural-transformation complex to the actual bar cochains
for induction and restriction. -/
def gamma (n : ℕ) : Bar.term k X W n ≃ₗ[k] (R (n+1) (D₀ X) ⟶ D₀ W) :=
  (psi k H X W n).trans (gammaInv k H (D₀ X) (D₀ W) n).symm

theorem gamma_apply (n : ℕ) (f : Bar.term k X W n) :
    b n X W (gamma k H X W n f) = psiMap k H X W n f := by
  exact congrArg ((t₀).realize n X W)
    ((gammaInv k H (D₀ X) (D₀ W) n).apply_symm_apply (psi k H X W n f))

theorem gamma_symm_apply (n : ℕ) (f : R (n+1) (D₀ X) ⟶ D₀ W) :
    psiMap k H X W n ((gamma k H X W n).symm f) = b n X W f := by
  rw [← gamma_apply, LinearEquiv.apply_symm_apply]

theorem gamma_d (n : ℕ) (f : Bar.term k X W n) :
    gamma k H X W (n+1) (Bar.d k (T) X W n f) =
      CatLib.Bar.d (a).counit (n+1) (D₀ X) ≫ gamma k H X W n f := by
  apply (d₀).value_injective (n+1) (D₀ X) (D₀ W)
  refine (gamma_apply k H X W (n+1) _).trans ?_
  rw [psiMap_d, ← gamma_apply k H X W n f, RegularTest.value_d]
  have e (Z : X₀) : ((d₀).coaction (D₀ Z)).coact = ((t₀).coaction Z).coact :=
    LinearMap.ext (doubleCoaction_central k H Z)
  exact congrArg₂ (fun α β => cartier H W.1.V X.1.V α β n (b n X W (gamma k H X W n f)))
    (e X).symm (e W).symm

theorem gamma_product (B : X₀) (m n : ℕ) (g : Bar.term k X W m) (f : Bar.term k W B n) :
    gamma k H X B (m+n) (Bar.cochainProduct k (T) X W B m n g f) =
      CatLib.Bar.liftMap (a).toComonad m (gamma k H X W m g) n ≫ gamma k H W B n f := by
  apply (d₀).value_injective (m+n) (D₀ X) (D₀ B)
  refine (gamma_apply k H X B (m+n) _).trans ?_
  rw [psiMap_product, ← gamma_apply k H X W m g, ← gamma_apply k H W B n f]
  exact ((d₀).value_product n m (D₀ X) (D₀ W) (D₀ B)
    (gamma k H W B n f) (gamma k H X W m g)).symm

/-- FGS (71) directly in terms of the inverse cochain comparison. -/
theorem gamma_symm_basis {ι : Type*} [Fintype ι] (basis : Module.Basis ι k H)
    (n : ℕ) (f : R (n+1) (D₀ X) ⟶ D₀ W) (x : X.1.V) :
    psiMap k H X W n ((gamma k H X W n).symm f) x =
      ∑ u : Fin n → ι, basisTensor k H basis W.1.V n u
        (f.hom.hom (barWord k H (D₀ X) (n+1)
          (Fin.cons (1 : A) (dualReverse k H basis n u)) x)) := by
  rw [gamma_symm_apply]
  exact gamma_basis k H (D₀ X) (D₀ W) basis n f x

end CatLib.DavydovYetter.Hopf
