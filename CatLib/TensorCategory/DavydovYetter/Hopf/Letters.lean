/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:51:50 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Psi
public import CatLib.TensorCategory.DavydovYetter.Nested

/-! # Evaluation on tuples of vectors in arbitrary representations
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
local notation "L" => regular k H
open CatLib.DavydovYetter.Multilinear
local notation "B" => Bar.chain (𝟭 (FiniteModuleRep k H))
local notation "I" => 𝟙_ (FiniteModuleRep k H)

/-- A vector for each input representation in a word. -/
def letters : {n : ℕ} → Word (C) n → Type u
  | 0, _ => PUnit
  | _+1, w => w.1.V × letters w.2

/-- The pure tensor of these vectors with final scalar one. -/
def inputs : {n : ℕ} → (w : Word (C) n) → letters k H w → (B (I) w).V
  | 0, _, _ => (1 : k)
  | _+1, w, s => s.1 ⊗ₜ[k] inputs w.2 s.2

/-- Act on each letter, preserving the final coefficient. -/
def actOnLetters (Q : C) : {n : ℕ} → (w : Word (C) n) → letters k H w →
    (tensorPower H n Q.V →ₗ[k] (B Q w).V)
  | 0, _, _ => LinearMap.id
  | _+1, w, s => TensorProduct.map (w.1.eval s.1) (actOnLetters Q w.2 s.2)

variable (n : ℕ)

/-- All input modules equal the regular module. -/
def regularWord : (n : ℕ) → Word (C) n
  | 0 => PUnit.unit
  | n+1 => (L, regularWord n)

def generators : (n : ℕ) → letters k H (regularWord k H n)
  | 0 => PUnit.unit
  | n+1 => ((1 : H), generators n)

/-- The right-associated tensor product at a word of regular modules. -/
def regularPower (Q : C) : (n : ℕ) →
    tensorPower H n Q.V ≃ₗ[k] (B Q (regularWord k H n)).V
  | 0 => LinearEquiv.refl k Q.V
  | n+1 => TensorProduct.congr (LinearEquiv.refl k H) (regularPower Q n)

theorem actOnLetters_generators (Q : C) :
    actOnLetters k H Q (regularWord k H n) (generators k H n) =
      (regularPower k H Q n).toLinearMap := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : (L).eval (1 : H) = (LinearMap.id : H →ₗ[k] H) := LinearMap.ext fun a => mul_one a
    change TensorProduct.map ((L).eval (1 : H))
      (actOnLetters k H Q (regularWord k H n) (generators k H n)) = _
    rw [e, ih]
    rfl

end CatLib.DavydovYetter.Hopf
