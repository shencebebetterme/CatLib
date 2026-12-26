/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:52:20 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Letters

/-! # The two directions of the regular evaluation formula (63)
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
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "G" => Bar.comonad (T)
local notation "t" => identityTest k H
local notation "c" => Bar.comparison k (T)
open CatLib.DavydovYetter.Multilinear
local notation "B" => Bar.chain (𝟭 (FiniteModuleRep k H))
local notation "I" => 𝟙_ (FiniteModuleRep k H)

section Linear
variable {M N S Q R : Type u}
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup S] [Module k S] [AddCommGroup Q] [Module k Q]
  [AddCommGroup R] [Module k R]

omit [FiniteDimensional k H] in
theorem letter_step (l : H →ₗ[k] S) (a : M →ₗ[k] N)
    (b : N →ₗ[k] Q) (f : M ⊗[k] R →ₗ[k] Q) (v : R)
    (e : ∀ x, f (x ⊗ₜ[k] v) = b (a x)) (u : H ⊗[k] M) :
    f.lTensor S (TensorProduct.assoc k S M R (l.rTensor M u ⊗ₜ[k] v)) =
      TensorProduct.map l b (a.lTensor H u) := by
  induction u with
  | tmul h x =>
    rw [LinearMap.rTensor_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, e,
      LinearMap.lTensor_tmul, TensorProduct.map_tmul]
  | add s u hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]

end Linear

theorem part_orbit (X S : C) (x : X.V) (s : S.V) :
    (((T) X).part.app S).hom.hom (x ⊗ₜ[k] s) =
      (S.eval s).rTensor ((T) X).obj.V ((t).universal X x) := by
  refine (generator_orbit k H X ((T) X).obj ((T) X).part S x s).trans ?_
  unfold generator
  rw [← (T).unit_crossing]
  rfl

variable (X W : RelativeCenter (𝟭 (FiniteModuleRep k H))) (n : ℕ)

theorem read_letters (f : Bar.source (T) n X ⟶ W) (w : Word (C) n) (s : letters k H w)
    (x : X.1.V) :
    (Bar.nested (Bar.read (T) n X W f) w).hom.hom (x ⊗ₜ[k] inputs k H w s) =
      actOnLetters k H W.1 w s ((t).value n X W f x) := by
  induction n generalizing X with
  | zero =>
    rw [Bar.nested_read_zero, RegularTest.value_zero]
    change f.f.hom.hom (((T).unit X.1).hom.hom
      (TensorProduct.rid k X.1.V (x ⊗ₜ[k] (1 : k)))) =
      f.f.hom.hom (((T).unit X.1).hom.hom x)
    rw [TensorProduct.rid_tmul, one_smul]
  | succ n ih =>
    let S := w.1
    let R := (B (I) w.2).V
    let M := ((T) X.1).obj.V
    let z := Bar.nested (Bar.read (T) n ((G).obj X) W f) w.2
    let h := ((T) X.1).part.app S
    erw [Bar.nested_read (T) X W f w.1 w.2, (t).value_succ n X W]
    change z.hom.hom.lTensor S.V (TensorProduct.assoc k S.V M R
      (h.hom.hom (x ⊗ₜ[k] s.1) ⊗ₜ[k] inputs k H w.2 s.2)) = _
    dsimp only [h]
    rw [part_orbit]
    exact letter_step k H (S.eval s.1) ((t).value n ((G).obj X) W f)
      (actOnLetters k H W.1 w.2 s.2) z.hom.hom (inputs k H w.2 s.2)
      (ih ((G).obj X) f w.2 s.2) ((t).universal X.1 x)

/-- The value on any pure input is obtained by letting the factors of
the single tensor `psiMap f x` act on the given vectors in order. -/
theorem psiMap_letters (f : Bar.term k X W n) (w : Word (C) n) (s : letters k H w)
    (x : X.1.V) :
    (Bar.nested f.val w).hom.hom (x ⊗ₜ[k] inputs k H w s) =
      actOnLetters k H W.1 w s (psiMap k H X W n f x) := by
  obtain ⟨f, rfl⟩ := ((c) n X W).surjective f
  rw [psiMap_comparison, Bar.comparison_apply]
  exact read_letters k H X W n f w s x

/-- FGS (63) on every vector of the initial coefficient. -/
theorem psiMap_apply (f : Bar.term k X W n) (x : X.1.V) :
    psiMap k H X W n f x = (regularPower k H W.1 n).symm
      ((Bar.nested f.val (regularWord k H n)).hom.hom
        (x ⊗ₜ[k] inputs k H (regularWord k H n) (generators k H n))) := by
  rw [psiMap_letters, actOnLetters_generators, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

/-- Inverse of (63), with all tensor products associated to the right. -/
theorem psi_symm (g : X.1 ⟶ adjointPower k H n W.1) (w : Word (C) n)
    (s : letters k H w) (x : X.1.V) :
    (Bar.nested ((psi k H X W n).symm g).val w).hom.hom (x ⊗ₜ[k] inputs k H w s) =
      actOnLetters k H W.1 w s ((t).coordinates n W.1 (g.hom.hom x)) := by
  rw [psiMap_letters]
  have e : psiMap k H X W n ((psi k H X W n).symm g) = (t).realize n X W g :=
    congrArg ((t).realize n X W) ((psi k H X W n).apply_symm_apply g)
  rw [e]
  rfl

end CatLib.DavydovYetter.Hopf
