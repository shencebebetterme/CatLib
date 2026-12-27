/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:31:15 +08:00
-/
import CatLib.HopfAlgebra.Quantum.FRT

/-! Tests of the comatrix and coquasitriangular structures of the FRT algebra. -/

open TensorProduct CatLib CatLib.FRTAlgebra

universe u
variable {k : Type u} [Field k] {n : ℕ}

example (M : Matrix (Fin n × Fin n) (Fin n × Fin n) k)
    (Δ : FRTAlgebra M →ₐ[k] FRTAlgebra M ⊗[k] FRTAlgebra M)
    (ε : FRTAlgebra M →ₐ[k] k)
    (hΔ : ∀ i j, Δ (gen M i j) = ∑ l, gen M i l ⊗ₜ[k] gen M l j)
    (hε : ∀ i j, ε (gen M i j) = if i = j then 1 else 0) :
    Δ = Bialgebra.comulAlgHom k _ ∧ ε = Bialgebra.counitAlgHom k _ :=
  ⟨(existsUnique_comul_counit M).1.unique hΔ (isComatrix_gen M).comul_eq,
    (existsUnique_comul_counit M).2.unique hε (isComatrix_gen M).counit_eq⟩

example (R : Module.End k ((Fin n → k) ⊗[k] (Fin n → k))) (hu : IsUnit R)
    (h : IsQuantumYangBaxter R) :
    let e := (Pi.basisFun k (Fin n)).tensorProduct (Pi.basisFun k (Fin n))
    let M := LinearMap.toMatrix e e R
    ∃! q : CoquasitriangularForm k (FRTAlgebra M),
      ∀ i j c d, q.R.val (gen M i j ⊗ₜ[k] gen M c d) = M (i, c) (j, d) :=
  existsUnique_form (Pi.basisFun k (Fin n)) h hu
