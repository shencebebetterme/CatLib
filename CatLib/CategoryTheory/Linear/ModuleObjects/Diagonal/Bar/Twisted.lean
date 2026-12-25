/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:23:20 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Conjugate
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.PartialCounit


/-! # The bialgebra attached to an arbitrary multiplicative two-cocycle
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H
variable (x : (H ⊗[k] H)ˣ)

theorem twist_counits (h : TwistEquation k x) (a : H) :
    firstEps k H (twistedDelta x a) = a ∧ lastEps k H (twistedDelta x a) = a := by
  have p : firstEps k H (Δ a) = a := by
    change TensorProduct.lid k H ((counit (R := k)).rTensor H (comul a)) = _
    rw [rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
  have q : lastEps k H (Δ a) = a := by
    change TensorProduct.rid k H ((counit (R := k)).lTensor H (comul a)) = _
    rw [lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
  have e := counits_scalar x h
  change firstEps k H (innerAut k x (Δ a)) = a ∧ lastEps k H (innerAut k x (Δ a)) = a
  rw [map_inner, map_inner, p, q, inner_fixed, inner_fixed]
  change Commute (firstEps k H x.val) a ∧ Commute (lastEps k H x.val) a
  rw [e.1, e.2]
  exact ⟨Algebra.commutes _ _, Algebra.commutes _ _⟩

/-- A separate carrier for the bialgebra with conjugated coproduct. -/
def Twisted (_ : (H ⊗[k] H)ˣ) := H

instance : Ring (Twisted x) := inferInstanceAs (Ring H)
instance : Algebra k (Twisted x) := inferInstanceAs (Algebra k H)

/-- The original counit works even for an unnormalized solution of the
twist equation. -/
@[instance_reducible] def twistedBialgebra (h : TwistEquation k x) : Bialgebra k (Twisted x) := by
  change Bialgebra k H
  refine Bialgebra.ofAlgHom (twistedDelta x) ε (AlgHom.ext (twist_coassoc x h)) ?_ ?_
  · apply AlgHom.ext
    intro a
    exact (Algebra.TensorProduct.lid k H).injective (by
      exact (twist_counits x h a).1.trans ((Algebra.TensorProduct.lid k H).apply_symm_apply _).symm)
  · apply AlgHom.ext
    intro a
    exact (Algebra.TensorProduct.rid k k H).injective (by
      exact (twist_counits x h a).2.trans ((Algebra.TensorProduct.rid k k H).apply_symm_apply _).symm)

theorem twisted_comul (h : TwistEquation k x) (a : H) :
    letI := twistedBialgebra x h
    comul (R := k) (A := Twisted x) a = x.val * comul (R := k) a * x.inv := rfl

theorem twisted_counit (h : TwistEquation k x) (a : H) :
    letI := twistedBialgebra x h
    counit (R := k) (A := Twisted x) a = counit (R := k) a := rfl

end CatLib.ModuleObjects.Diagonal.Bar
