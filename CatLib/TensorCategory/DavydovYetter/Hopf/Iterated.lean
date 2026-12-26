/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:20:20 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.ModuleEquivalence
public import CatLib.CategoryTheory.Homological.Bar.ReductionIso

/-! # The iterated coadjoint representations in GHS (4.2)

At each step the middle leg of the coproduct acts on the remaining
word. The outer legs act on its first functional.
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

/-- Right-associated tensor powers with an arbitrary final representation. -/
def coadjointSpace (X : C) : ℕ → ModuleCat.{u} k
  | 0 => X.V
  | n+1 => ModuleCat.of k (A) ⊗ coadjointSpace X n

/-- The vector spaces of the iterated coadjoint representations. -/
def iteratedIso (X : C) : (n : ℕ) → coadjointSpace k H X n ≃ₗ[k] (P X n).V
  | 0 => LinearEquiv.refl k X.V
  | n+1 => TensorProduct.congr (LinearEquiv.refl k (A)) (iteratedIso X n) ≪≫ₗ (c) (P X n)

/-- Insert the first functional. -/
def prependDual (X : C) (n : ℕ) (p : A) : (P X n).V →ₗ[k] (P X (n+1)).V :=
  ((c) (P X n)).toLinearMap.comp (TensorProduct.mk k (A) (P X n).V p)

theorem prependDual_apply (X : C) (n : ℕ) (p : A) (x : (P X n).V) :
    prependDual k H X n p x = (c) (P X n) (p ⊗ₜ[k] x) := rfl

/-- Pure tensors in coadjoint coordinates. -/
def word (X : C) : (n : ℕ) → (Fin n → A) → X.V → (P X n).V
  | 0, _, x => x
  | n+1, w, x => prependDual k H X n (w 0) (word X n (w ∘ Fin.succ) x)

theorem word_cons (X : C) (n : ℕ) (p : A) (w : Fin n → A) (x : X.V) :
    word k H X (n+1) (Fin.cons p w) x = prependDual k H X n p (word k H X n w x) := by
  simp only [word, Fin.cons_zero, Fin.cons_succ, Function.comp_def]

theorem word_ext (X : C) (n : ℕ) {E : Type*} [AddCommGroup E] [Module k E]
    {f g : (P X n).V →ₗ[k] E}
    (h : ∀ w x, f (word k H X n w x) = g (word k H X n w x)) : f = g := by
  induction n with
  | zero => exact LinearMap.ext (h Fin.elim0)
  | succ n ih =>
    apply coadjoint_ext k H (X := P X n)
    intro p z
    let l := prependDual k H X n p
    refine LinearMap.congr_fun (ih (f := f.comp l) (g := g.comp l) ?_) z
    intro w x
    have e := h (Fin.cons p w) x
    rw [word_cons] at e
    exact e

theorem word_action (X : C) (n : ℕ) (p : A) (w : Fin n → A) (x : X.V) (h : H)
    {ι : Type*} {κ : ι → Type*} (r : Coalgebra.Repr k h ι)
    (s : ∀ i, Coalgebra.Repr k (r.right i) (κ i)) :
    (P X (n+1)).ρ h (word k H X (n+1) (Fin.cons p w) x) =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index,
        prependDual k H X n (translate k H p (r.left i) ((s i).right j))
          ((P X n).ρ ((s i).left j) (word k H X n w x)) := by
  rw [word_cons, prependDual_apply]
  erw [coadjoint_action k H (P X n) p _ h r s]
  simp only [map_sum]
  rfl

end CatLib.DavydovYetter.Hopf
