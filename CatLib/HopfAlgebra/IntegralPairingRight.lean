/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:29:58 +08:00
-/
module

public import CatLib.HopfAlgebra.IntegralPairingNakayama
public import CatLib.HopfAlgebra.IntegralPairingTrace

/-! # Right integrals and the trace formula (EGNO 7.10.10(v)–(viii))

The two expansions in dual bases are transposes of one another.
The second expansion applied to the unit identifies the values of the
dual integral on a right integral and on its image under the antipode.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntegralPairing

open Module Coalgebra HopfAlgebra WithConv
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Dual k H)
local notation "ε" => Bialgebra.counitAlgHom k H

variable {I : H} {L : WithConv (H →ₗ[k] k)} {ι : Type*}

local notation "S" => LinearEquiv.ofBijective (antipode k (A := H)) (finite_antipode_bijective k H)

/-- The second identity of EGNO 7.10.10(vi) in inverse-antipode notation. -/
theorem expand_left (hI : I ∈ leftIntegrals ε) (hL : L ∈ leftIntegrals (dualCounit k H))
    (r : Coalgebra.Repr k I ι) (x : H) :
    ∑ i ∈ r.index, L.ofConv (x * r.right i) • (S).symm (r.left i) = L.ofConv I • x := by
  apply (S).injective
  rw [map_sum, map_smul]
  simp only [map_smul, LinearEquiv.apply_symm_apply]
  exact integral_expansion k H hL hI r x

/-- The same dual bases expand the other variable of the Frobenius form. -/
theorem expand_right (hI : I ∈ leftIntegrals ε) (hL : L ∈ leftIntegrals (dualCounit k H))
    (r : Coalgebra.Repr k I ι) (x : H) :
    ∑ i ∈ r.index, L.ofConv ((S).symm (r.left i) * x) • r.right i = L.ofConv I • x := by
  by_cases nz : L = 0
  · subst L
    simp
  apply (form_bijective k H hL nz).injective
  refine LinearMap.ext fun y => ?_
  have h := congrArg (form k H L x) (expand_left k H hI hL r y)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    form_apply, smul_eq_mul] at h ⊢
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans h

/-- A right integral becomes a left integral under the antipode. -/
theorem antipode_mem_left (hI : I ∈ rightIntegrals ε) :
    antipode k I ∈ leftIntegrals ε := by
  intro a
  obtain ⟨x, rfl⟩ := (finite_antipode_bijective k H).surjective a
  change antipode k x * antipode k I = Coalgebra.counit (R := k) (antipode k x) • _
  rw [counit_antipode, ← antipode_mul_antidistrib, hI, map_smul]
  rfl

/-- A dual left integral takes equal values on a right integral and
the corresponding left integral. -/
theorem apply_antipode (hI : I ∈ rightIntegrals ε) (hL : L ∈ leftIntegrals (dualCounit k H)) :
    L.ofConv (antipode k I) = L.ofConv I := by
  let r := ℛ k I
  have h := expand_right k H (antipode_mem_left k H hI) hL (antipodeRepr k H r) 1
  have e := congrArg (antipode k) (contract_leftIntegral k H hL r)
  have inv (x : H) : (S).symm (antipode k x) = x := (S).symm_apply_apply x
  simp only [antipodeRepr, inv, mul_one] at h
  simp only [map_sum, map_smul, antipode_one] at e
  have u := congrArg (Coalgebra.counit (R := k)) (h.symm.trans e)
  simpa using u

/-- EGNO 7.10.10(v), right integral form. -/
theorem apply_rightIntegral_ne_zero (hL : L ∈ leftIntegrals (dualCounit k H)) (nz : L ≠ 0)
    (hI : I ∈ rightIntegrals ε) (ne : I ≠ 0) : L.ofConv I ≠ 0 := by
  rw [← apply_antipode k H hI hL]
  exact apply_leftIntegral_ne_zero k H hL nz (antipode_mem_left k H hI)
    ((map_ne_zero_iff _ (finite_antipode_bijective k H).injective).mpr ne)

/-- EGNO 7.10.10(viii), with a normalized right integral. -/
theorem trace_antipode_sq_right (hI : I ∈ rightIntegrals ε)
    (hL : L ∈ leftIntegrals (dualCounit k H)) (norm : L.ofConv I = 1) :
    LinearMap.trace k H (antipode k ^ 2) = Coalgebra.counit (R := k) I * L.ofConv 1 := by
  rw [trace_antipode_sq k H (antipode_mem_left k H hI) hL
    ((apply_antipode k H hI hL).trans norm), counit_antipode]

end CatLib.IntegralPairing
