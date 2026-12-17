/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:18:21 +08:00
-/
module

public import CatLib.HopfAlgebra.IntegralPairing
public import CatLib.HopfAlgebra.Heisenberg.Linear
public import CatLib.HopfAlgebra.QuasiRep.IntegralLine

/-! # The Frobenius form of a dual integral (EGNO 7.10.10)

Convolution cancellation gives the formula that moves a coproduct through
an integral. Via the Heisenberg action this makes all translates of any
nonzero integral span the dual. The resulting Frobenius equivalence also
identifies the integral line in the original Hopf algebra.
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

variable {L : WithConv (H →ₗ[k] k)} {ι κ : Type*}

/-- Left invariance in the convolution algebra, tested on all functionals. -/
theorem contract_leftIntegral (hL : L ∈ leftIntegrals (dualCounit k H)) {x : H}
    (r : Coalgebra.Repr k x ι) :
    ∑ i ∈ r.index, (L.ofConv (r.right i) : k) • r.left i = (L.ofConv x : k) • (1 : H) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro f
  have h := congrArg (fun a : D => a.ofConv x) (hL (toConv f))
  rw [map_sub, map_sum, map_smul]
  change (toConv f * L).ofConv x = f 1 * L.ofConv x at h
  rw [r.convMul_apply] at h
  simp only [map_smul, smul_eq_mul, mul_comm (L.ofConv _) _]
  exact sub_eq_zero.mpr h

/-- Move a coproduct between the arguments of the Frobenius form.
Here the antipode appears on the first component of the left argument. -/
theorem integral_switch (hL : L ∈ leftIntegrals (dualCounit k H)) {x y : H}
    (r : Coalgebra.Repr k x ι) (s : Coalgebra.Repr k y κ) :
    ∑ i ∈ r.index, (L.ofConv (r.right i * y) : k) • antipode k (r.left i) =
      ∑ j ∈ s.index, (L.ofConv (x * s.right j) : k) • s.left j := by
  let F : WithConv (H →ₗ[k] H) := toConv (∑ i ∈ r.index,
    (L.ofConv.comp (LinearMap.mulLeft k (r.right i))).smulRight (antipode k (r.left i)))
  let G : WithConv (H →ₗ[k] H) := toConv
    ((L.ofConv.comp (LinearMap.mulLeft k x)).smulRight (1 : H))
  have hF (a : H) : F.ofConv a =
      ∑ i ∈ r.index, (L.ofConv (r.right i * a) : k) • antipode k (r.left i) := by
    simp [F]
  have e : toConv (antipode k (A := H)) * F = G := by
    apply WithConv.ext
    refine LinearMap.ext fun a => ?_
    let t := ℛ k a
    have h := congrArg (antipode k) (contract_leftIntegral k H hL (r.mul t))
    rw [t.convMul_apply]
    simp only [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
      Finset.sum_product, map_sum, map_smul, antipode_mul_antidistrib, antipode_one] at h
    rw [Finset.sum_comm] at h
    simp only [hF, Finset.mul_sum, mul_smul_comm]
    exact h
  have eq : F = toConv (LinearMap.id : H →ₗ[k] H) * G := by
    rw [← e, ← mul_assoc, LinearMap.id_mul_antipode, one_mul]
  rw [← hF, eq, s.convMul_apply]
  simp [G]

/-- Right translation of a dual integral, viewed as a map into the dual space. -/
def form (L : D) : H →ₗ[k] Dual k H :=
  LinearMap.flip (L.ofConv.compRight _ ∘ₗ LinearMap.mul k H)

omit [FiniteDimensional k H] in
@[simp] theorem form_apply (L : D) (x y : H) : form k H L x y = L.ofConv (y * x) := rfl

variable (hL : L ∈ leftIntegrals (dualCounit k H))
include hL

/-- Every endomorphism of the dual sends the integral into its space of
right translates. This is the cyclicity argument from the Heisenberg double. -/
private theorem heisenberg_mem_range (z : Dual k H ⊗[k] H) :
    HeisenbergDouble.tensorEndEquiv k H z L.ofConv ∈ LinearMap.range (form k H L) := by
  induction z with
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ ha hb
  | tmul φ y =>
    let e := LinearEquiv.ofBijective (antipode k (A := H)) (finite_antipode_bijective k H)
    let s := ℛ k y
    refine ⟨∑ j ∈ s.index, φ (e.symm (s.left j)) • s.right j, ?_⟩
    refine LinearMap.ext fun x => ?_
    let r := ℛ k x
    have h := congrArg (φ.comp e.symm.toLinearMap) (integral_switch k H hL r s)
    have inv (t : H) : e.symm (antipode k t) = t := e.symm_apply_apply t
    rw [HeisenbergDouble.tensorEndEquiv_tmul, r.convMul_apply]
    simp only [map_sum, map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe, inv,
      LinearMap.sum_apply, LinearMap.smul_apply, form_apply, LinearMap.mulRight_apply,
      smul_eq_mul, mul_comm (L.ofConv _) _] at h ⊢
    exact h.symm

/-- EGNO 7.10.10(iv). The form of a nonzero dual integral is nondegenerate. -/
theorem form_bijective (nz : L ≠ 0) : Function.Bijective (form k H L) := by
  have hn : L.ofConv ≠ 0 := fun h => nz (WithConv.ext h)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hn
  have surj : Function.Surjective (form k H L) := by
    intro g
    obtain ⟨z, hz⟩ := (HeisenbergDouble.tensorEndEquiv k H).surjective (f.smulRight g)
    have h := heisenberg_mem_range k H hL z
    rw [hz, LinearMap.smulRight_apply, hf, one_smul] at h
    exact h
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mpr surj, surj⟩

/-- EGNO 7.10.10(v). Every nonzero left integral pairs nontrivially
with every nonzero left integral in the dual. -/
theorem apply_leftIntegral_ne_zero (nz : L ≠ 0) {I : H}
    (hI : I ∈ leftIntegrals ε) (ne : I ≠ 0) : L.ofConv I ≠ 0 := by
  intro hz
  apply ne
  apply (form_bijective k H hL nz).injective
  refine LinearMap.ext fun x => ?_
  rw [form_apply, hI x, map_smul, hz, smul_zero, map_zero]
  rfl

omit hL in
/-- No algebraic closure is needed for the integral line in the Hopf case. -/
theorem finrank_leftIntegrals : Module.finrank k (leftIntegrals ε) = 1 := by
  obtain ⟨f, hf, nz⟩ := exists_dual_leftIntegral k H
  let e := LinearEquiv.ofBijective _ (form_bijective k H hf nz)
  exact finrank_leftIntegrals_of_frobenius ε e
    (fun a b c => congrArg f.ofConv (mul_assoc c a b).symm)

omit hL in
/-- Choose a pair of left integrals normalized by evaluation. -/
theorem exists_normalized_pair :
    ∃ I ∈ leftIntegrals ε, ∃ L ∈ leftIntegrals (dualCounit k H), L.ofConv I = 1 := by
  obtain ⟨I, hI, nz⟩ := exists_leftIntegral k H
  obtain ⟨f, hf, nf⟩ := exists_dual_leftIntegral k H
  refine ⟨(f.ofConv I)⁻¹ • I, (leftIntegrals ε).smul_mem _ hI, f, hf, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (apply_leftIntegral_ne_zero k H hf nf hI nz)]

/-- EGNO 7.10.10(vi), after applying the antipode. This version works
before normalization and makes sense without choosing an inverse map. -/
theorem integral_expansion {I : H} (hI : I ∈ leftIntegrals ε)
    (r : Coalgebra.Repr k I ι) (x : H) :
    ∑ i ∈ r.index, L.ofConv (x * r.right i) • r.left i = L.ofConv I • antipode k x := by
  let s := ℛ k x
  have h : ∑ j ∈ s.index, Coalgebra.counit (R := k) (s.right j) • s.left j = x := by
    simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
      congrArg (TensorProduct.rid k H) (sum_tmul_counit_eq s)
  rw [← integral_switch k H hL s r]
  have e := congrArg (fun a => L.ofConv I • antipode k a) h
  simp only [map_sum, map_smul, Finset.smul_sum] at e
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) e
  rw [hI, map_smul, smul_eq_mul, mul_comm, mul_smul]
  rfl

end CatLib.IntegralPairing
