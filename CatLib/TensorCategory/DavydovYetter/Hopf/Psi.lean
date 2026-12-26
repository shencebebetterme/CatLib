/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:49:23 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.RegularModels
public import CatLib.TensorCategory.DavydovYetter.Hopf.RegularProduct
public import CatLib.TensorCategory.DavydovYetter.CochainProduct

/-! # Intertwining tensor coordinates for Davydov–Yetter cochains

The coefficient objects are given as central modules. The equivalence
`doubleEquivalence` supplies exactly the double representations of FGS §5.3.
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
open YetterDrinfeld
local notation "C" => FiniteModuleRep k H
local notation "Z" => RelativeCenter (𝟭 (FiniteModuleRep k H))
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "G" => Bar.comonad (T)
local notation "Y" => Bar.centralPush (forgetFinite k H)
local notation "t" => identityTest k H
local notation "c" => Bar.comparison k (T)
local notation "δ₀" => fun X => coefficient k H (CategoryTheory.Functor.obj (Y) X)

/-- Right-associated tensor powers with the adjoint action, including
the original representation in degree zero. -/
abbrev adjointPower (n : ℕ) (W : C) := (t).iterate n W

theorem adjointPower_succ (n : ℕ) (W : C) :
    adjointPower k H (n+1) W = adjoint k H (adjointPower k H n W) := rfl

variable (X W : RelativeCenter (𝟭 (FiniteModuleRep k H))) (n : ℕ)

/-- FGS (63). The source is the space of actual natural families. -/
def psi : Bar.term k X W n ≃ₗ[k] (X.1 ⟶ adjointPower k H n W.1) :=
  ((c) n X W).symm.trans ((t).readLinear n X W)

/-- The tensor-valued map underlying the equivariant morphism. -/
def psiMap : Bar.term k X W n →ₗ[k] X.1.V →ₗ[k] tensorPower H n W.1.V :=
  ((t).realizeLinear n X W).comp (psi k H X W n).toLinearMap

theorem psiMap_comparison (f : Bar.source (T) n X ⟶ W) :
    psiMap k H X W n ((c) n X W f) = (t).value n X W f := by
  exact congrArg ((t).value n X W) (((c) n X W).symm_apply_apply f)

/-- The full complex of intertwiners into iterated adjoint modules. -/
abbrev adjointComplex := (t).complex X W

/-- FGS Lemma 5.2, with a universe lift for the category of families. -/
def psiIso :
    Bar.complex k (T) X W ≅
      ((ModuleCat.uliftFunctor.{u+1,u} k).mapHomologicalComplex _).obj (adjointComplex k H X W) :=
  (Bar.comparisonIso k (T) X W).symm ≪≫
    ((ModuleCat.uliftFunctor.{u+1,u} k).mapHomologicalComplex _).mapIso ((t).iso X W)

theorem psi_d (f : Bar.term k X W n) :
    psi k H X W (n+1) (Bar.d k (T) X W n f) = (t).d X W n (psi k H X W n f) := by
  obtain ⟨g, rfl⟩ := ((c) n X W).surjective f
  change psi k H X W (n+1) ((c) (n+1) X W
    (CatLib.Bar.d (G).ε (n+1) X ≫ ((c) n X W).symm _)) = _
  unfold psi
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact ((t).d_read n X W g).symm

theorem psiMap_d (f : Bar.term k X W n) :
    psiMap k H X W (n+1) (Bar.d k (T) X W n f) =
      cartier H W.1.V X.1.V (δ₀ X) (δ₀ W) n (psiMap k H X W n f) := by
  change (t).realize _ X W (psi k H X W (n+1) _) = _
  rw [psi_d]
  exact (t).realize_d n X W _

theorem psiMap_injective : Function.Injective (psiMap k H X W n) :=
  ((t).realize_injective n X W).comp (psi k H X W n).injective

theorem psiIso_apply (f : Bar.term k X W n) :
    (psiIso k H X W).hom.f n f = ULift.up (psi k H X W n f) := rfl

/-- FGS (68) for natural cochains of any degree, with the order
of the two blocks specified by `after`. -/
theorem psiMap_product (B : Z) (m : ℕ) (g : Bar.term k X W m) (f : Bar.term k W B n) :
    psiMap k H X B (m+n) (Bar.cochainProduct k (T) X W B m n g f) =
      RegularTest.reindex H (W := X.1.V) (B := B.1.V) (Nat.add_comm n m)
        ((-1 : ℤ)^(n*m) • (after H (W := W.1.V) (B := B.1.V) n (psiMap k H W B n f) m ∘ₗ
          psiMap k H X W m g)) := by
  obtain ⟨g, rfl⟩ := ((c) m X W).surjective g
  obtain ⟨f, rfl⟩ := ((c) n W B).surjective f
  rw [Bar.cochainProduct_comparison, psiMap_comparison, psiMap_comparison, psiMap_comparison]
  exact (t).value_product n m X W B f g

end CatLib.DavydovYetter.Hopf
