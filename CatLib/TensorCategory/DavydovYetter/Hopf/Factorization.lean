/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:49:40 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.LegConvolution
public import CatLib.HopfAlgebra.QuantumDouble.BraidingLegs
public import CatLib.HopfAlgebra.QuantumDouble.PairedProjections

/-! # The isomorphism of the double with the tensor square in FGS §5.5

Under factorizability, contracting the monodromy tensor is invertible.
This supplies the missing tensor factor in the range of the paired
projections. No splitting hypothesis on the field is needed.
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
open QuasitriangularStructure
attribute [local instance] hopfCop reverseHopf
local notation "T" => H ⊗[k] H
local notation "S" => antipode k («A» := H)
variable (q : QuasitriangularStructure k H)
local notation "P" => negative k H q
local notation "Q" => positive k H q
local notation "L" => leg k H
local notation "ι₀" => ofReverseBialgebra k H

/-- The algebra map exists for every quasitriangular structure. -/
def xi : B →ₐ[k] T := paired (P) (Q)

local notation "Ξ" => xi k H q

theorem xi_ofAlgebra (h : H) :
    Ξ (ofAlgebra k H h) = comul (R := k) h :=
  paired_diagonal (P) (Q) (ofBialgebra k H)
    (negative_ofAlgebra k H q) (positive_ofAlgebra k H q) h

theorem negative_ofReverse (φ : A) :
    P (ofReverse k H φ) = L (q.R⁻¹).val φ :=
  negative_dual k H q (show D from φ)

theorem positive_ofReverse (φ : A) :
    Q (ofReverse k H φ) = L q.flipped.val φ :=
  positive_dual k H q (show D from φ)

theorem xi_ofReverse (φ : A) :
    Ξ (ofReverse k H φ) =
      TensorProduct.map (L (q.R⁻¹).val) (L q.flipped.val) (comul (R := k) φ) := by
  change paired (P) (Q) ((ι₀) φ) = _
  rw [paired_apply, ← CoalgHomClass.map_comp_comul_apply, TensorProduct.map_map]
  exact congrArg₂ (fun f g : (A) →ₗ[k] H => TensorProduct.map f g (comul (R := k) φ))
    (LinearMap.ext (negative_ofReverse k H q)) (LinearMap.ext (positive_ofReverse k H q))

/-- The convolution quotient on the second family of generators is
the transpose of the Drinfeld map. -/
theorem quotient_ofReverse (φ : A) :
    quotientMap (P) (Q) (ofReverse k H φ) = L (q.R.val * q.flipped.val) φ := by
  let m := (ι₀).toCoalgHom.convPrecomp («A» := H)
  let s := toConv ((S) ∘ₗ (P).toCoalgHom.toLinearMap)
  let t := toConv (Q).toCoalgHom.toLinearMap
  have e : m s = toConv (L q.R.val) := by
    refine WithConv.ext (LinearMap.ext fun f => ?_)
    change S (P (ofReverse k H f)) = L q.R.val f
    rw [negative_ofReverse]
    exact q.antipode_inverse_leg (show D from f).ofConv
  have d : m t = toConv (L q.flipped.val) :=
    WithConv.ext (LinearMap.ext (positive_ofReverse k H q))
  change m (s * t) φ = _
  rw [map_mul, e, d, ← leg_mul]

theorem xi_surjective (hq : q.IsFactorizable) : Function.Surjective (Ξ) := by
  apply (paired_surjective_iff (P) (Q) (ofBialgebra k H)
    (negative_ofAlgebra k H q) (positive_ofAlgebra k H q)).mpr
  intro h
  obtain ⟨φ, rfl⟩ := (q.factorizable_iff.mp hq).2 h
  exact ⟨ofReverse k H (toConv φ), quotient_ofReverse k H q (toConv φ)⟩

theorem xi_bijective (hq : q.IsFactorizable) : Function.Bijective (Ξ) := by
  have d : Module.finrank k (B) = Module.finrank k (T) := by
    rw [finrank_reconstructed, Module.finrank_tensorProduct, pow_two]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (Ξ).toLinearMap) d).mpr (xi_surjective k H q hq), xi_surjective k H q hq⟩

/-- The isomorphism used in FGS Proposition 5.6. -/
def xiEquiv (hq : q.IsFactorizable) : B ≃ₐ[k] T :=
  AlgEquiv.ofBijective (Ξ) (xi_bijective k H q hq)

@[simp] theorem xiEquiv_apply (hq : q.IsFactorizable) (x : B) :
    xiEquiv k H q hq x = Ξ x := rfl

end CatLib.DavydovYetter.Hopf
