/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:22:18 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Iterated
public import CatLib.CategoryTheory.Homological.AugmentedHochschildFaces

/-! # The boundary in coadjoint coordinates

The alternating internal faces have negative sign in the cochain
differential and the last face uses the source representation.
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

variable (X : FiniteModuleRep k (reconstructed k H))

theorem tail_zero (w : Fin 1 → A) (x : X.V) :
    (t X 0).hom.hom (w₀ X 1 w x) = X.ρ ((j₀) (w 0)) x :=
  centralModule_apply k H X (w 0) x

/-- Merge the first pair, then apply the shorter alternating sum after
the first letter, with a minus sign. -/
theorem tail_succ (n : ℕ) (w : Fin (n+2) → A) (x : X.V) :
    (t X (n+1)).hom.hom (w₀ X (n+2) w x) =
      w₀ X (n+1) (Fin.cons (w 0 * w 1) (fun j => w j.succ.succ)) x -
        prependDual k H (L X) n (w 0)
          ((t X n).hom.hom (w₀ X (n+1) (w ∘ Fin.succ) x)) := by
  let v := w ∘ Fin.succ
  let z := w₀ X n (v ∘ Fin.succ) x
  let u := w₀ X (n+1) v x
  have e := (coadjoint_mul k H (P (L X) n) (w 0) (w 1) z).trans
    (word_cons k H (L X) n (w 0 * w 1) (fun j => w j.succ.succ) x).symm
  exact congrArg₂ (fun a b : (P (L X) (n+1)).V => a - b) e (coadjoint_map k H (t X n) (w 0) u)

/-- The numerical formula, tested against an arbitrary linear map.
Using the identity gives the formula for the boundary itself. -/
theorem tail_word (n : ℕ) {E : Type*} [AddCommGroup E] [Module k E]
    (f : (P (L X) n).V →ₗ[k] E) (w : Fin (n+1) → A) (x : X.V) :
    f ((t X n).hom.hom (w₀ X (n+1) w x)) =
      internalFaces (· * ·) n (fun v => f (w₀ X n v x)) w +
        ((-1 : ℤ)^n) • f (w₀ X n (w ∘ Fin.castSucc)
          (X.ρ ((j₀) (w (Fin.last n))) x)) := by
  induction n with
  | zero =>
    rw [tail_zero, pow_zero, one_smul, internalFaces, zero_add]
    rfl
  | succ n ih =>
    let v := w ∘ Fin.succ
    let g := f.comp (prependDual k H (L X) n (w 0))
    rw [tail_succ, map_sub]
    change _ - g ((t X n).hom.hom (w₀ X (n+1) v x)) = _
    rw [ih g v, pow_succ, mul_neg_one, neg_smul, sub_add_eq_sub_sub,
      sub_eq_add_neg _ (_ • _)]
    simp only [internalFaces, word_cons]
    rfl

end CatLib.DavydovYetter.Hopf
