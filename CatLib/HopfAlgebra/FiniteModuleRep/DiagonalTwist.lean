/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:55:57 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.DiagonalUnit
public import CatLib.HopfAlgebra.FiniteModuleRep.TwistEquivalence
public import CatLib.HopfAlgebra.Quantum.PairIntertwine
public import CatLib.HopfAlgebra.SkewTensor

/-! # Restriction along the coproduct is strong monoidal for quasitriangular H

Twisting the tensor square by the R-matrix in positions 2 and 3
makes the coproduct a bialgebra map. FGS §5.5 after Proposition 5.6.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H]
open Coalgebra WithConv HopfAlgebra YetterDrinfeld
open scoped RingTheory.LinearMap ModuleCat
local notation "C" => FiniteModuleRep k H
namespace Diagonal
local notation "B" => H ⊗[k] H
local notation "T" => FiniteModuleRep k (B)
local notation "l₀" => (Algebra.TensorProduct.includeLeft : H →ₐ[k] B)
local notation "r₀" => (Algebra.TensorProduct.includeRight : H →ₐ[k] B)
local notation "δ₀" => Bialgebra.comulAlgHom k H
local notation "U" => restrict k (δ₀)
local notation "S" => antipode k (A := H)
local notation "J" => FiniteModuleRep.unit k H
local notation "I" => FiniteModuleRep.unit k (B)
open TwistedBy QuasitriangularStructure
local notation "l₂" => (SkewGeneration.left : H →ₐc[k] B)
local notation "r₂" => (SkewGeneration.right : H →ₐc[k] B)
variable (q : QuasitriangularStructure k H)
local notation "W" => pairTwist (r₂) (l₂) q

theorem inclusions_commute (x y : H) : Commute ((r₂) x) ((l₂) y) := by
  change ((1 : H) ⊗ₜ[k] x) * (y ⊗ₜ[k] 1) = (y ⊗ₜ[k] 1) * (1 ⊗ₜ[k] x)
  simp [Algebra.TensorProduct.tmul_mul_tmul]

theorem normalized : IsBialgebraTwist k (W) :=
  pairTwist_isTwist (r₂) (l₂) q (inclusions_commute k H)

theorem twisted_comul (x : H) :
    TensorProduct.map (comul (R := k)) (comul (R := k)) (comul (R := k) x) =
      ((W)⁻¹).val * comul (R := k) (comul (R := k) x) * (W).val :=
  pair_comul (r₂) (l₂) q (inclusions_commute k H) comul (diagonal_conv k H) x

local notation "hW" => normalized k H q

/-- The original coproduct, now considered as a bialgebra map. -/
def twistedDiagonal :
    letI := bialgebra (W) (hW)
    H →ₐc[k] TwistedBy (W) := by
  letI := bialgebra (W) (hW)
  exact BialgHom.ofAlgHom (show H →ₐ[k] TwistedBy (W) from δ₀)
    (AlgHom.ext (diagonal_counit k H)) (AlgHom.ext (twisted_comul k H q))

/-- The identity on modules followed by bialgebra restriction. -/
@[instance_reducible] def monoidal : (U).Monoidal := by
  letI := bialgebra (W) (hW)
  letI := retagMonoidal (W) (hW)
  letI := restrictMonoidal k (twistedDiagonal k H q)
  exact (inferInstance : ((retagEquivalence (W)).functor ⋙
    restrict k (twistedDiagonal k H q).toAlgHom).Monoidal)

variable (X Y : FiniteModuleRep k (H ⊗[k] H))

/-- The underlying map of the lax tensor comparison. -/
def tensorator : (X.V ⊗[k] Y.V) →ₗ[k] (X.V ⊗[k] Y.V) := by
  letI : (U).Monoidal := monoidal k H q
  let u := @Functor.LaxMonoidal.μ (T) _ inferInstance (C) _ inferInstance (U) inferInstance X Y
  exact u.hom.hom

/-- The underlying map of the oplax tensor comparison used in FGS. -/
def inverseTensorator : (X.V ⊗[k] Y.V) →ₗ[k] (X.V ⊗[k] Y.V) := by
  letI : (U).Monoidal := monoidal k H q
  let u := @Functor.OplaxMonoidal.δ (T) _ inferInstance (C) _ inferInstance (U) inferInstance X Y
  exact u.hom.hom

theorem monoidal_μ (t : X.V ⊗[k] Y.V) :
    tensorator k H q X Y t = X.tensorAction Y (W).val t := rfl

theorem monoidal_δ (t : X.V ⊗[k] Y.V) :
    inverseTensorator k H q X Y t = X.tensorAction Y ((W)⁻¹).val t := rfl

/-- The component formula following FGS Proposition 5.6. -/
theorem inverseTensorator_tmul {ι : Type*} (s : Finset ι) (a b : ι → H)
    (e : q.R.val = ∑ i ∈ s, a i ⊗ₜ[k] b i) (x : X.V) (y : Y.V) :
    inverseTensorator k H q X Y (x ⊗ₜ[k] y) = ∑ i ∈ s,
      X.ρ ((1 : H) ⊗ₜ[k] S (a i)) x ⊗ₜ[k] Y.ρ (b i ⊗ₜ[k] (1 : H)) y := by
  rw [monoidal_δ, tensorAction_apply_tmul, pairTwist_inv, ← q.antipode_first_R, e]
  simp only [map_sum, LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul,
    TensorProduct.map_tmul, eval_apply]
  rfl

end Diagonal

end CatLib.FiniteModuleRep
