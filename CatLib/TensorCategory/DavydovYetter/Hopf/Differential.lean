/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:23:36 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Tail

/-! # The reduced Hopf differential in every degree

Inputs are listed from left to right in GHS (4.14). The product in
`internalFaces` is reversed convolution, and the outer faces use the two
given representations of the double.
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
local notation "B" => reconstructed k H
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
local notation "C" => FiniteModuleRep k H
local notation "Y₀" => FiniteModuleRep k (reconstructed k H)
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "V" => FiniteModuleRep.restrict k (ofAlgebra k H)
local notation "j₀" => ofReverse k H
local notation "Z" => CategoryTheory.Functor.obj (HopfDouble.Relative.free (T))
local notation "c" => coadjointIso k H
local notation "T₀" => HopfDouble.Relative.monad (T)
local notation "res" => CategoryTheory.Functor.obj (V)
local notation "E₀" => centralModuleFunctor k H
attribute [local instance] CatLib.Bar.monadAdditive CatLib.Bar.monadLinear
local notation "P" => MonadBar.term (T₀)
open AugmentedHochschild
local notation "L" => fun X => Monad.Algebra.A (CategoryTheory.Functor.obj (E₀) X)
local notation "t" => fun X => MonadBar.tail (T₀) (CategoryTheory.Functor.obj (E₀) X)
local notation "w₀" => fun X => word k H (L X)

variable (X X' : FiniteModuleRep k (reconstructed k H))

/-- The leftmost term uses the dual action on the target. -/
theorem head_word (n : ℕ) (f : P (L X) n ⟶ L X') (w : Fin (n+1) → A) (x : X.V) :
    ((T₀).map f ≫ ((E₀).obj X').a).hom.hom (w₀ X (n+1) w x) =
      X'.ρ ((j₀) (w 0)) (f.hom.hom (w₀ X n (w ∘ Fin.succ) x)) :=
  (congrArg ((E₀).obj X').a.hom.hom
    (coadjoint_map k H f (w 0) (w₀ X n (w ∘ Fin.succ) x))).trans
      (centralModule_apply k H X' (w 0) _)

/-- GHS Corollary 4.3, formula (4.14). -/
theorem differential_word (n : ℕ) (f : P (L X) n ⟶ L X') (w : Fin (n+1) → A) (x : X.V) :
    (MonadBar.differential (T₀) ((E₀).obj X) ((E₀).obj X') n f).hom.hom (w₀ X (n+1) w x) =
      (show (L X').V from X'.ρ ((j₀) (w 0)) (f.hom.hom (w₀ X n (w ∘ Fin.succ) x))) -
        internalFaces (· * ·) n (fun v => f.hom.hom (w₀ X n v x)) w -
        ((-1 : ℤ)^n) • f.hom.hom (w₀ X n (w ∘ Fin.castSucc)
          (X.ρ ((j₀) (w (Fin.last n))) x)) := by
  rw [← sub_add_eq_sub_sub]
  exact congrArg₂ (fun a b : X'.V => a - b) (head_word k H X X' n f w x)
    (tail_word k H X n f.hom.hom w x)

/-- The reduced cochain complex with degree n term the H-intertwiners
out of the n-fold coadjoint representation. -/
abbrev doubleComplex := MonadBar.complex (T₀) ((E₀).obj X) ((E₀).obj X') k

end CatLib.DavydovYetter.Hopf
