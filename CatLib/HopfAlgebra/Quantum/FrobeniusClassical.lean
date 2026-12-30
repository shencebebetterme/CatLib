/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:10:33 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.FrobeniusComparison
public import CatLib.HopfAlgebra.Quantum.FrobeniusTensor

/-! # Identifying the target of the quantum Frobenius projection

The comparison of the Serre algebra with the quotient primitives extends
to an isomorphism of enveloping bialgebras. Its inverse changes the
codomain of the canonical quotient, preserving both the ordinary kernel
and the coinvariant condition.
-/

@[expose] public section
noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace UniversalEnvelopingAlgebra

variable {k L M : Type*} [CommRing k] [LieRing L] [LieRing M]
  [LieAlgebra k L] [LieAlgebra k M] (e : L ≃ₗ⁅k⁆ M)

def bialgMap : UniversalEnvelopingAlgebra k L →ₐc[k] UniversalEnvelopingAlgebra k M :=
  liftPrimitive k ((ι k).comp e.toLieHom) (fun x => isPrimitiveElem_ι k (e x))

theorem bialgMap_ι (x : L) : bialgMap e (ι k x) = ι k (e x) :=
  lift_ι_apply k ((ι k).comp e.toLieHom) x

theorem bialgMap_comp_symm :
    (bialgMap e).comp (bialgMap e.symm) = BialgHom.id k (UniversalEnvelopingAlgebra k M) := by
  have h : (bialgMap e).toAlgHom.comp (bialgMap e.symm).toAlgHom =
      AlgHom.id k (UniversalEnvelopingAlgebra k M) := by
    apply algHom_ext_ι k
    intro x
    change bialgMap e (bialgMap e.symm (ι k x)) = ι k x
    rw [bialgMap_ι,bialgMap_ι,e.apply_symm_apply]
  exact BialgHom.ext (fun x => DFunLike.congr_fun h x)

/-- A Lie algebra equivalence induces a bialgebra equivalence of enveloping algebras. -/
def bialgCongr : UniversalEnvelopingAlgebra k L ≃ₐc[k] UniversalEnvelopingAlgebra k M :=
  BialgEquiv.ofBialgHom (bialgMap e) (bialgMap e.symm) (bialgMap_comp_symm e)
    (bialgMap_comp_symm e.symm)

@[simp] theorem bialgCongr_ι (x : L) : bialgCongr e (ι k x) = ι k (e x) :=
  bialgMap_ι e x

end UniversalEnvelopingAlgebra

namespace CatLib.QuantumGroup.Lusztig
open Coalgebra
open scoped TensorProduct

variable {k ι : Type*} [Field k] [CharZero k] [DecidableEq ι] (D : Datum k ι)
    {l : ℕ} (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
    (bij : Function.Bijective (serreComparison D odd hl hp))

local notation "S" => Specialized D
local notation "U₀" => UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k D.A)
local notation "Fr" => frobeniusProjection D odd hl hp
local notation "σ" => LieEquiv.ofBijective (serreComparison D odd hl hp) bij
local notation "T" => UniversalEnvelopingAlgebra.bialgCongr (LieEquiv.symm σ)

/-- Frobenius with values in the enveloping algebra of the original Serre presentation. -/
def frobeniusClassical (bij : Function.Bijective (serreComparison D odd hl hp)) :
    S →ₐc[k] U₀ :=
  (UniversalEnvelopingAlgebra.bialgCongr
    (LieEquiv.ofBijective (serreComparison D odd hl hp) bij).symm).toBialgHom.comp Fr

local notation "F" => frobeniusClassical D odd hl hp bij

theorem frobeniusClassical_apply (x : S) : F x = T (Fr x) := rfl

theorem frobeniusClassical_surjective : Function.Surjective F :=
  (T).surjective.comp (frobeniusProjection_surjective D odd hl hp)

@[simp] theorem frobeniusClassical_torus (i : ι) : F (specialize D (torus D i)) = 1 := by
  rw [frobeniusClassical_apply,frobeniusProjection_torus,map_one]

@[simp] theorem frobeniusClassical_torusInv (i : ι) : F (specialize D (torusInv D i)) = 1 := by
  rw [frobeniusClassical_apply,frobeniusProjection_torusInv,map_one]

/-- Both signs and all orders, including zero. -/
theorem frobeniusClassical_dp (s : Half) (i : ι) (n : ℕ) :
    F (dp D s i n) = if l ∣ n then ((n/l).factorial : k)⁻¹ •
      (UniversalEnvelopingAlgebra.ι k
        (match s with | .pos => Serre.genE k D.A i | .neg => Serre.genF k D.A i)) ^ (n/l)
      else 0 := by
  have e : (σ).symm (periodRoot D odd hl hp s i) =
      match s with | .pos => Serre.genE k D.A i | .neg => Serre.genF k D.A i := by
    apply (σ).symm_apply_eq.mpr
    cases s
    · exact (serreComparison_gen D odd hl hp i).2.1.symm
    · exact (serreComparison_gen D odd hl hp i).2.2.symm
  rw [frobeniusClassical_apply,frobeniusProjection_dp]
  split
  · rw [map_smul,map_pow,UniversalEnvelopingAlgebra.bialgCongr_ι,e]
  · rw [map_zero]

theorem frobeniusClassical_dp_pos (i : ι) (n : ℕ) :
    F (dp D .pos i n) = if l ∣ n then ((n/l).factorial : k)⁻¹ •
      (UniversalEnvelopingAlgebra.ι k (Serre.genE k D.A i)) ^ (n/l) else 0 :=
  frobeniusClassical_dp D odd hl hp bij .pos i n

theorem frobeniusClassical_dp_neg (i : ι) (n : ℕ) :
    F (dp D .neg i n) = if l ∣ n then ((n/l).factorial : k)⁻¹ •
      (UniversalEnvelopingAlgebra.ι k (Serre.genF k D.A i)) ^ (n/l) else 0 :=
  frobeniusClassical_dp D odd hl hp bij .neg i n

theorem frobeniusClassical_ker :
    LinearMap.ker (F).toLinearMap = LinearMap.ker (Fr).toLinearMap := by
  ext x
  change T (Fr x) = 0 ↔ Fr x = 0
  rw [← map_zero (T)]
  exact (T).injective.eq_iff

theorem frobeniusClassical_coinvariant_iff (x : S) :
    Algebra.TensorProduct.map (AlgHom.id k S) (F).toAlgHom (comul x) = x ⊗ₜ[k] 1 ↔
      Algebra.TensorProduct.map (AlgHom.id k S) (Fr).toAlgHom (comul x) = x ⊗ₜ[k] 1 := by
  let e := Algebra.TensorProduct.congr (AlgEquiv.refl (R := k) (A₁ := S)) (T).toAlgEquiv
  rw [← e.injective.eq_iff]
  simp only [e,Algebra.TensorProduct.congr_apply,AlgEquiv.refl_toAlgHom,
    Algebra.TensorProduct.map_tmul,AlgHom.id_apply,map_one,← AlgHom.comp_apply,
    ← Algebra.TensorProduct.map_comp,AlgHom.id_comp]
  rfl

end CatLib.QuantumGroup.Lusztig
