/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:39:14 +08:00
-/
module

public import CatLib.Models.SlTwo.PieriRigidity
public import CatLib.Models.SlTwo.QuantumFusion
public import CatLib.HopfAlgebra.Quantum.SL2.StandardPairing
public import CatLib.CategoryTheory.Monoidal.Duality.SelfPairing

/-! # Fusion structure on the quantum tilting quotient

The fundamental module is self-dual before taking the quotient. Its
pairing descends along the monoidal projection. The alcove Pieri rule
then supplies duals for all objects with the original tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Weyl
open CategoryTheory MonoidalCategory QuantumGroup
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {q : kˣ} {ℓ : ℕ}
    (h : IsPrimitiveRoot ((q : k)^2) (ℓ+2))
    [TensorStable (Tilting.qtrace q).relation]

local notation "V" => CategoryTheory.Functor.obj (Tilting.project q) (Tilting.standard q)

/-- The invariant form on the fundamental object descends to the trace quotient. -/
@[instance_reducible] def fundamentalPairing (pos : 0 < ℓ) : ExactPairing (V) (V) :=
  letI := standardPairing (not_self_inverse h) (qint_ne_zero h (m := 2) (by omega))
  mapExactPairing (Tilting.project q) (Tilting.standard q) (Tilting.standard q)

/-- Its loop scalar is minus the quantum integer [2]. -/
theorem fundamentalPairing_loop (pos : 0 < ℓ) :
    letI := fundamentalPairing h pos
    η_ (V) (V) ≫ ε_ (V) (V) = -(quantumInteger k q 2) • 𝟙 (𝟙_ (Tilting.Quotient q)) :=
  SelfPairing.map_loop (Tilting.project q)
    (standardPairing (not_self_inverse h) (qint_ne_zero h (m := 2) (by omega))) _
    (standardPairing_loop (not_self_inverse h) (qint_ne_zero h (m := 2) (by omega)))

/-- The positive-level quotient is fusion with its divided-power tensor
product and the abelian structure given by the alcove Schur family. -/
@[instance_reducible] def fusionCategory (pos : 0 < ℓ) :
    FusionCategory k (Tilting.Quotient q) := by
  letI := fundamentalPairing h pos
  letI : HasRightDual (V) := ⟨V⟩
  letI : HasLeftDual (V) := ⟨V⟩
  exact (pieri h pos).fusionCategory

end CatLib.QuantumSL2.Weyl
