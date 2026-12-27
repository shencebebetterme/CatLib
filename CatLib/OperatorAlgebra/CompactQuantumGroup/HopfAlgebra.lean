/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:19:45 +08:00
-/
module

public import CatLib.OperatorAlgebra.CompactQuantumGroup.MatrixCoefficients
public import Mathlib.RingTheory.HopfAlgebra.Basic

@[expose] public section

/-! # Algebraic Hopf structure on the matrix coefficients

The tensor product in the Hopf algebra is algebraic. Its coproduct
intertwines the inclusion in the spatial tensor product and the
C*-algebra coproduct. -/

namespace CatLib.CompactMatrixQuantumGroup.IsHopfStarSubalgebra

open scoped TensorProduct

variable {A : Type*} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
    {S : StarSubalgebra ℂ A} (h : IsHopfStarSubalgebra Δ S)

/-- A local Hopf algebra instance using the given scalar action on the
coefficient algebra. -/
noncomputable abbrev hopf (h : IsHopfStarSubalgebra Δ S) : HopfAlgebra ℂ S :=
  let δ := h.2.choose
  let ε := h.2.choose_spec.choose
  let σ := h.2.choose_spec.choose_spec.choose
  let h₀ := h.2.choose_spec.choose_spec.choose_spec
  letI : Coalgebra ℂ S :=
    { comul := δ.toAlgHom.toLinearMap
      counit := ε.toLinearMap
      coassoc := h₀.2.1
      rTensor_counit_comp_comul := h₀.2.2.1
      lTensor_counit_comp_comul := h₀.2.2.2.1 }
  letI : Bialgebra ℂ S :=
    Bialgebra.mk' ℂ S (map_one ε) (map_mul ε _ _) (map_one δ) (map_mul δ _ _)
  { antipode := σ
    mul_antipode_rTensor_comul := h₀.2.2.2.2.1
    mul_antipode_lTensor_comul := h₀.2.2.2.2.2 }

theorem comul_inclusion (x : S) :
    letI := h.hopf
    CStarMinTensor.ofAlgTensor A A
      (TensorProduct.map S.subtype.toAlgHom.toLinearMap S.subtype.toAlgHom.toLinearMap
        (Coalgebra.comul (R := ℂ) x)) = Δ x :=
  h.2.choose_spec.choose_spec.choose_spec.1 x

theorem comul_star (x : S) :
    letI := h.hopf
    Coalgebra.comul (R := ℂ) (star x) = star (Coalgebra.comul (R := ℂ) x) :=
  map_star h.2.choose x

end CatLib.CompactMatrixQuantumGroup.IsHopfStarSubalgebra
