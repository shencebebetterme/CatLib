/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 16:48:54 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.UniversalRUniqueness
public import CatLib.HopfAlgebra.QuantumDouble.UniversalR

/-! # Comparing ordered realizations of the quantum double

The canonical intertwining relation determines the multiplication.
If both inclusions preserve the coproduct and counit, the resulting
comparison is a bialgebra equivalence and preserves the R-matrix.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open Coalgebra Module WithConv HopfAlgebra
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 190000

universe u v
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Dual k H)
local notation "B₀" => reconstructed k H
attribute [local instance] dualCopHopfAlgebra

/-- Check a homomorphism on the ordinary algebra and the reversed dual. -/
theorem reconstructed_ext {E : Type*} [Semiring E] [Algebra k E] {f g : B₀ →ₐ[k] E}
    (hi : ∀ x, f (ofAlgebra k H x) = g (ofAlgebra k H x))
    (hj : ∀ y, f (ofDual k H y) = g (ofDual k H y)) : f = g := by
  apply AlgHom.ext
  intro x
  obtain ⟨t, rfl⟩ := (ordered_bijective k H).2 x
  induction t with
  | tmul a b =>
    change f (ofAlgebra k H a * ofDual k H b) = g (ofAlgebra k H a * ofDual k H b)
    rw [map_mul, map_mul, hi, hj]
  | add s t hs ht => simp only [map_add, hs, ht]

variable {E : Type v} [Ring E] [Bialgebra k E]
    (i : H →ₐc[k] E) (j : WithConv (Module.Dual k H) →ₐc[k] E)

variable (intertwines : ∀ a : H, (canonicalImage k H i.toAlgHom j.toAlgHom).val *
      Algebra.TensorProduct.map i.toAlgHom i.toAlgHom (comul a) =
    Algebra.TensorProduct.map i.toAlgHom i.toAlgHom (TensorProduct.comm k H H (comul a)) *
      (canonicalImage k H i.toAlgHom j.toAlgHom).val)
    (bij : Function.Bijective (OrderedPresentation.ordered i.toAlgHom j.toAlgHom))

/-- Comparison as algebras, in the order fixed by the tensor coordinates. -/
def algebraComparison : B₀ ≃ₐ[k] E :=
  (presentationEquiv k H).symm.trans
    (equivOfCanonicalIntertwiner k H i.toAlgHom j.toAlgHom intertwines bij)

local notation "e" => algebraComparison k H i j intertwines bij

theorem algebraComparison_left (x : H) : e (ofAlgebra k H x) = i x := by
  rw [← presentationEquiv_left, algebraComparison, AlgEquiv.trans_apply,
    AlgEquiv.symm_apply_apply]
  exact OrderedPresentation.equiv_left _ _ _ _ _ x

theorem algebraComparison_right (y : D) : e (ofDual k H y) = j y := by
  rw [← presentationEquiv_right, algebraComparison, AlgEquiv.trans_apply,
    AlgEquiv.symm_apply_apply]
  exact OrderedPresentation.equiv_right _ _ _ _ _ y

theorem comul_on_generator {A : Type*} [Ring A] [Bialgebra k A]
    (f : A →ₐc[k] B₀) (g : A →ₐc[k] E) (h : ∀ a, e (f a) = g a) (x : A) :
    Algebra.TensorProduct.map (e).toAlgHom (e).toAlgHom (comul (f x)) =
      comul (R := k) (e (f x)) := by
  change TensorProduct.map (e).toLinearMap (e).toLinearMap (comul (R := k) (f x)) = _
  rw [h, ← CoalgHomClass.map_comp_comul_apply f, ← CoalgHomClass.map_comp_comul_apply g,
    TensorProduct.map_map]
  have eq : (e).toLinearMap ∘ₗ f.toCoalgHom.toLinearMap = g.toCoalgHom.toLinearMap :=
    LinearMap.ext h
  exact congrArg (fun a : A →ₗ[k] E => TensorProduct.map a a (comul x)) eq

/-- The isomorphism of Hopf algebras fixing both inclusions. -/
def bialgebraComparison : B₀ ≃ₐc[k] E :=
  BialgEquiv.ofAlgEquiv e
    (reconstructed_ext k H
      (fun x => by
        change counit (R := k) (e (ofAlgebra k H x)) = counit (R := k) (ofAlgebra k H x)
        rw [algebraComparison_left, CoalgHomClass.counit_comp_apply]
        exact (CoalgHomClass.counit_comp_apply (ofBialgebra k H) x).symm)
      (fun x => by
        change counit (R := k) (e (ofDual k H x)) = counit (R := k) (ofDual k H x)
        rw [algebraComparison_right, CoalgHomClass.counit_comp_apply]
        exact (CoalgHomClass.counit_comp_apply (ofDualBialgebra k H) x).symm))
    (reconstructed_ext k H
      (comul_on_generator k H i j intertwines bij (ofBialgebra k H) i
        (algebraComparison_left k H i j intertwines bij))
      (comul_on_generator k H i j intertwines bij (ofDualBialgebra k H) j
        (algebraComparison_right k H i j intertwines bij)))

theorem map_comparison_R :
    Algebra.TensorProduct.map (e).toAlgHom (e).toAlgHom (universalR k H).val = (canonicalImage k H i.toAlgHom j.toAlgHom).val := by
  let b := Module.finBasis k H
  rw [universalR_eq_sum k H b, canonicalImage_eq_sum k H b, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  change e (ofAlgebra k H (b a)) ⊗ₜ[k] e (ofDual k H (toConv (b.coord a))) = _
  rw [algebraComparison_left, algebraComparison_right]
  rfl

end CatLib.QuantumDouble
