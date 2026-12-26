/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:12:07 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.FreeDual

/-! # Coordinates and actions on the central monad for Hopf algebra representations

GHS Proposition 4.1 and equations (4.20)–(4.21).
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
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
local notation "C" => FiniteModuleRep k H
local notation "X₀" => RelativeCenter (𝟭 (FiniteModuleRep k H))
local notation "Y₀" => FiniteModuleRep k (reconstructed k H)
local notation "Z₀" => FiniteModuleRep k (ReverseDual k H)
local notation "U" => forgetFinite k H
local notation "P" => finiteRelative k (forgetFinite k H)
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "V" => FiniteModuleRep.restrict k (ofAlgebra k H)
local notation "W" => FiniteModuleRep.restrict k (ofReverse k H)
local notation "Y" => Bar.centralPush (forgetFinite k H)
local notation "F" => CategoryTheory.Equivalence.functor (doubleEquivalence k H)
local notation "N" => CategoryTheory.Equivalence.functor (moduleEquivalence k H)
local notation "M" => RelativeCenter (forgetFinite k H)
local notation "G" => dualModule k H
local notation "L" => freeFinite k (A)
local notation "a" => freeFiniteAdjunction k (A)
local notation "b" => Sigma.snd (cofreeAdjunction k H)
local notation "ι₀" => ofAlgebra k H
local notation "j₀" => ofReverse k H
local notation "Z" => CategoryTheory.Functor.obj (HopfDouble.Relative.free (T))
local notation "η₀" => HopfDouble.Relative.unit (T)
local notation "ρ₀" => fun X => FiniteModuleRep.ρ (CategoryTheory.Functor.obj (F) (Z X))

/-- The vector space of the central monad, in dual-first coordinates. -/
def coadjointIso (X : C) :
    (A) ⊗[k] X.V ≃ₗ[k] (Z X).1.V :=
  ((FiniteModuleRep.forget k (A)).mapIso (freeDualIso k H X)).toLinearEquiv

local notation "c" => coadjointIso k H

/-- The unit inserts the unit of the dual, i.e. the original counit. -/
theorem coadjoint_unit (X : C) (x : X.V) :
    (c) X ((1 : A) ⊗ₜ[k] x) = (η₀ X).hom.hom x :=
  freeDualIso_unit k H X x

/-- Left multiplication on the dual factor, (4.20). -/
theorem coadjoint_left (X : C) (f g : A) (x : X.V) :
    ρ₀ X ((j₀) f) ((c) X (g ⊗ₜ[k] x)) = (c) X ((f*g) ⊗ₜ[k] x) :=
  ((freeDualIso k H X).hom.comm f (g ⊗ₜ[k] x)).symm

theorem coadjoint_tmul (X : C) (f : A) (x : X.V) :
    (c) X (f ⊗ₜ[k] x) = ρ₀ X ((j₀) f) ((η₀ X).hom.hom x) := by
  rw [← coadjoint_unit, coadjoint_left, mul_one]

variable {ι : Type*} {κ : ι → Type*}

/-- The H-action in (4.4) and (4.21) for every choice of coproduct
expansions. The original action on the vector uses the middle leg. -/
theorem coadjoint_action (X : C) (f : A) (x : X.V) (h : H)
    (r : Coalgebra.Repr k h ι) (s : ∀ i, Coalgebra.Repr k (r.right i) (κ i)) :
    (Z X).1.ρ h ((c) X (f ⊗ₜ[k] x)) =
      (c) X (∑ u ∈ r.index, ∑ v ∈ (s u).index, translate k H f (r.left u) ((s u).right v)
        ⊗ₜ[k] X.ρ ((s u).left v) x) := by
  change ρ₀ X ((ι₀) h) _ = _
  rw [coadjoint_tmul, ← Module.End.mul_apply, ← map_mul, doubleCross k H f h r s]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [coadjoint_tmul, (η₀ X).comm]
  rfl

/-- Maps of representations act on the second factor. -/
theorem coadjoint_map {X X' : C} (t : X ⟶ X') (f : A) (x : X.V) :
    ((T).map t).hom.hom ((c) X (f ⊗ₜ[k] x)) = (c) X' (f ⊗ₜ[k] t.hom.hom x) := by
  rw [coadjoint_tmul, coadjoint_tmul]
  refine (((F).map ((T).free.map t)).comm ((j₀) f) ((η₀ X).hom.hom x)).trans ?_
  exact congrArg (ρ₀ X' ((j₀) f))
    (congrArg (fun g : X ⟶ (Z X').1 => g.hom.hom x) ((T).unit_natural t))

/-- The central monad action on any coefficient is restriction along
the embedding of the dual in the double. -/
theorem coadjoint_counit (N' : X₀) (f : A) (x : N'.1.V) :
    ((T).counit N').hom.hom ((c) N'.1 (f ⊗ₜ[k] x)) = ((F).obj N').ρ ((j₀) f) x := by
  rw [coadjoint_tmul]
  refine (((F).map ((T).adjunction.counit.app N')).comm ((j₀) f)
    ((η₀ N'.1).hom.hom x)).trans ?_
  exact congrArg (((F).obj N').ρ ((j₀) f))
    (congrArg (fun g : N'.1 ⟶ N'.1 => g.hom.hom x) ((T).unit_counit N'))

/-- GHS (4.5), the multiplication of the central monad. -/
theorem coadjoint_mul (X : C) (f g : A) (x : X.V) :
    ((T).adjunction.toMonad.μ.app X).hom.hom
      ((c) (Z X).1 (f ⊗ₜ[k] (c) X (g ⊗ₜ[k] x))) = (c) X ((f*g) ⊗ₜ[k] x) :=
  (coadjoint_counit k H (Z X) f _).trans (coadjoint_left k H X f g x)

end CatLib.DavydovYetter.Hopf
