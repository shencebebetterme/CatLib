/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:08:44 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Double
public import CatLib.HopfAlgebra.IntegralPairingNakayama
public import CatLib.HopfAlgebra.QuantumDouble.CrossRelation

/-! # The cross relation in dual-first order

Apply the antipode to the desired identity. This reverses multiplication
and exchanges the two orderings with the usual cross relation.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
local notation "A" => ReverseDual k H
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H

/-- In (4.4) and (4.8), the outer legs of the coproduct translate a functional. -/
def translate (f : A) (a c : H) : A :=
  (show D from toConv ((show Module.Dual k H from f.ofConv) ∘ₗ LinearMap.mulRight k c ∘ₗ
    LinearMap.mulLeft k (antipode k a)))

omit [FiniteDimensional k H] in
@[simp]
theorem translate_apply (f : A) (a c x : H) :
    (translate k H f a c).ofConv (Coopposite.of x) =
      f.ofConv (Coopposite.of (antipode k a * x * c)) := rfl

theorem translate_eq (f : A) (a c : H) :
    (show D from translate k H f a c) =
      translateDual k H (show D from f) (antipode k c) (antipode k a) := by
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  rw [translateDual_apply, HasBijectiveAntipode.inverse_antipode]
  rfl

variable {ι : Type*} {κ : ι → Type*}

/-- The second relation of GHS (4.8) for any Sweedler expansions. -/
theorem doubleCross (f : A) (h : H) (r : Coalgebra.Repr k h ι)
    (s : ∀ i, Coalgebra.Repr k (r.right i) (κ i)) :
    ofAlgebra k H h * ofReverse k H f =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index,
        ofReverse k H (translate k H f (r.left i) ((s i).right j)) *
          ofAlgebra k H ((s i).left j) := by
  apply (finite_antipode_bijective k (B)).1
  simp only [map_sum, antipode_mul_antidistrib, antipode_ofReverse, antipode_ofAlgebra]
  rw [cross_relation_repr k H (show D from f) _ (IntegralPairing.antipodeRepr k H r)
    (fun i => IntegralPairing.antipodeRepr k H (s i))]
  simp only [map_sum, IntegralPairing.antipodeRepr, ordered_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun t => ofAlgebra k H (antipode k ((s i).left j)) * ofDual k H t)
    (translate_eq k H f (r.left i) ((s i).right j)).symm

end CatLib.DavydovYetter.Hopf
