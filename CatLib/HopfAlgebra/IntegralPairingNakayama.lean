/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:21:41 +08:00
-/
module

public import CatLib.HopfAlgebra.IntegralPairingFrobenius

/-! # The Nakayama identity for a left integral of the dual (EGNO 7.18.12)

The map sending a functional to the first leg of a left integral contracted
against it is injective by the Frobenius expansion. Contracting both sides
of the proposed identity gives exactly the integral switching formula.
The inverse character then cancels the twist by convolution.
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

/-- EGNO's distinguished character, with the convention of §6.5. -/
abbrev distinguishedCharacter : H →ₐ[k] k :=
  integralCharacter ε (finrank_leftIntegrals k H)

/-- The Radford and Nakayama conventions for the distinguished character agree. -/
theorem modulus_character (m : HopfModulus k H) : m.character = distinguishedCharacter k H :=
  m.character_eq (finrank_leftIntegrals k H)

theorem coincident_iff_distinguishedCharacter :
    HasCoincidentIntegrals ε ↔ distinguishedCharacter k H = ε := by
  rw [← modulus_character k H (default : HopfModulus k H)]
  exact HopfModulus.coincident_iff _

omit [FiniteDimensional k H] in
/-- The inverse of a character for convolution is its composite with the antipode. -/
theorem character_inverse (a : H →ₐ[k] k) :
    toConv a.toLinearMap * toConv (a.toLinearMap ∘ₗ antipode k) = 1 := by
  let f := a.convPostcomp (C := H)
  change f (toConv LinearMap.id) * f (toConv (antipode k)) = 1
  rw [← map_mul, LinearMap.id_mul_antipode, map_one]

omit [FiniteDimensional k H] in
/-- Every algebra character is fixed by the square of the antipode. -/
theorem character_antipode_sq (a : H →ₐ[k] k) (x : H) :
    a (antipode k (antipode k x)) = a x := by
  let b := AlgHom.ofLinearMap (a.toLinearMap ∘ₗ antipode k)
    (by simp) (fun y z => by simp [antipode_mul_antidistrib, mul_comm])
  have h := left_inv_eq_right_inv (character_inverse k H a) (character_inverse k H b)
  exact congrArg (fun f : D => f.ofConv x) h.symm

/-- The antipode switches the two legs in any expansion of a coproduct. -/
def antipodeRepr {x : H} (r : Coalgebra.Repr k x ι) :
    Coalgebra.Repr k (antipode k x) ι where
  index := r.index
  left i := antipode k (r.right i)
  right i := antipode k (r.left i)
  eq := by
    have e : comul (R := k) (antipode k x) = TensorProduct.map (antipode k) (antipode k)
        (TensorProduct.comm k H H (comul (R := k) x)) :=
      LinearMap.congr_fun comul_antipode_reverse x
    rw [e, ← r.eq]
    simp

/-- Contract against the second leg of a nonzero left integral. -/
def contraction (r : Coalgebra.Repr k I ι) : Dual k H →ₗ[k] H :=
  ∑ i ∈ r.index, (Module.Dual.eval k H (r.right i)).smulRight (r.left i)

omit [FiniteDimensional k H] in
theorem contraction_apply (r : Coalgebra.Repr k I ι) (f : Dual k H) :
    contraction k H r f = ∑ i ∈ r.index, f (r.right i) • r.left i := by
  simp [contraction]

/-- The first leg of a nonzero left integral spans the whole algebra as
the contraction on the second leg varies. -/
theorem contraction_bijective (hI : I ∈ leftIntegrals ε) (nz : I ≠ 0)
    (r : Coalgebra.Repr k I ι) : Function.Bijective (contraction k H r) := by
  obtain ⟨f, hf, nf⟩ := exists_dual_leftIntegral k H
  have hn := apply_leftIntegral_ne_zero k H hf nf hI nz
  have surj : Function.Surjective (contraction k H r) := by
    intro a
    obtain ⟨x, hx⟩ := (finite_antipode_bijective k H).surjective a
    refine ⟨(f.ofConv I)⁻¹ • (form k H f).flip x, ?_⟩
    rw [map_smul, contraction_apply]
    change (f.ofConv I)⁻¹ • (∑ i ∈ r.index, f.ofConv (x * r.right i) • r.left i) = a
    rw [integral_expansion k H hf hI r, inv_smul_smul₀ hn, hx]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq).mpr surj, surj⟩

/-- EGNO 7.18.12, first formula, for any finite expansion of `Δx`. -/
theorem nakayama (hL : L ∈ leftIntegrals (dualCounit k H)) {x : H}
    (r : Coalgebra.Repr k x ι) (y : H) :
    L.ofConv (y * antipode k (antipode k x)) =
      ∑ i ∈ r.index, distinguishedCharacter k H (r.right i) * L.ofConv (r.left i * y) := by
  obtain ⟨t, ht, nz⟩ := exists_leftIntegral k H
  let s := ℛ k t
  let a := distinguishedCharacter k H
  suffices eq : form k H L (antipode k (antipode k x)) =
      ∑ i ∈ r.index, a (r.right i) • (form k H L).flip (r.left i) by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.flip_apply,
      form_apply, smul_eq_mul] using LinearMap.congr_fun eq y
  apply (contraction_bijective k H ht nz s).injective
  apply (finite_antipode_bijective k H).injective
  have h (u : H) : contraction k H s ((form k H L).flip u) =
      L.ofConv t • antipode k u := by
    rw [contraction_apply]
    exact integral_expansion k H hL ht s u
  rw [contraction_apply, map_sum, map_sum, map_sum]
  simp only [form_apply, map_smul, h]
  rw [integral_switch k H hL s (antipodeRepr k H (antipodeRepr k H r))]
  refine Finset.sum_congr rfl fun i _ => ?_
  change L.ofConv (t * antipode k (antipode k (r.right i))) • _ = _
  have ht' (u : H) : t * u = a u • t :=
    mul_eq_integralCharacter_smul ε (finrank_leftIntegrals k H) t ht u
  rw [ht', map_smul, character_antipode_sq, smul_eq_mul, mul_smul]
  rfl

/-- EGNO 7.18.12, second formula. Applying the inverse character on
the second leg cancels the distinguished character in the first formula. -/
theorem nakayama_inverse (hL : L ∈ leftIntegrals (dualCounit k H)) {x : H}
    (r : Coalgebra.Repr k x ι) (y : H) :
    ∑ i ∈ r.index, L.ofConv (y * antipode k (antipode k (r.left i))) *
      distinguishedCharacter k H (antipode k (r.right i)) = L.ofConv (x * y) := by
  let a := distinguishedCharacter k H
  let f := toConv (L.ofConv ∘ₗ LinearMap.mulLeft k y ∘ₗ antipode k ∘ₗ antipode k)
  let g := toConv (form k H L y)
  have h : f = g * toConv a.toLinearMap := by
    apply WithConv.ext
    refine LinearMap.ext fun z => ?_
    rw [(ℛ k z).convMul_apply]
    exact (nakayama k H hL (ℛ k z) y).trans
      (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  have e : f * toConv (a.toLinearMap ∘ₗ antipode k) = g := by
    rw [h, mul_assoc, character_inverse, mul_one]
  have u := congrArg (fun u : D => u.ofConv x) e
  change (f * toConv (a.toLinearMap ∘ₗ antipode k)).ofConv x = g.ofConv x at u
  rw [r.convMul_apply] at u
  exact u

/-- EGNO 7.18.12, unimodular case. A common nonzero left and right
integral suffices, and the functional itself can even vanish. -/
theorem nakayama_unimodular (hI : I ∈ leftIntegrals ε) (hIr : I ∈ rightIntegrals ε)
    (nz : I ≠ 0) (hL : L ∈ leftIntegrals (dualCounit k H)) (x y : H) :
    L.ofConv (y * antipode k (antipode k x)) = L.ofConv (x * y) := by
  have ha : distinguishedCharacter k H = ε :=
    (integralCharacter_eq_iff ε (finrank_leftIntegrals k H) hI nz ε).mpr hIr
  let r := ℛ k x
  rw [nakayama k H hL r y, ha]
  have e := congrArg (fun a => L.ofConv (TensorProduct.rid k H a * y)) (sum_tmul_counit_eq r)
  simp only [map_sum, TensorProduct.rid_tmul, one_smul, Finset.sum_mul, smul_mul_assoc,
    map_smul, smul_eq_mul] at e
  exact e

/-- With equality of the integral spaces as the unimodularity hypothesis. -/
theorem nakayama_of_coincident (h : HasCoincidentIntegrals ε)
    (hL : L ∈ leftIntegrals (dualCounit k H)) (x y : H) :
    L.ofConv (y * antipode k (antipode k x)) = L.ofConv (x * y) := by
  obtain ⟨t, ht, nz⟩ := exists_leftIntegral k H
  exact nakayama_unimodular k H ht ((show leftIntegrals ε = rightIntegrals ε from h) ▸ ht)
    nz hL x y

end CatLib.IntegralPairing
