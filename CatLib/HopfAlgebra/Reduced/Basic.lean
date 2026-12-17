/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:23:21 +08:00
-/
module

public import CatLib.HopfAlgebra.Reduced.Subbialgebra
public import CatLib.HopfAlgebra.Reduced.Translation
public import Mathlib.Algebra.CharP.Algebra

/-!
# Commutative Hopf algebras in characteristic zero are reduced (EGNO 5.10.5)

The proof uses invariant derivations and Krull intersection at the identity,
followed by translation to an arbitrary field-valued point. An arbitrary
element lies in a finite-type subbialgebra. We only need the inverse of a
point from the ambient Hopf algebra, so that subbialgebra need not be stable
under the antipode.
-/

@[expose] public section
namespace CatLib

open WithConv
set_option backward.isDefEq.respectTransparency false

namespace HopfReduction

variable {k A H K : Type*} [Field k] [CommRing A] [Bialgebra k A] [CommRing H]
    [HopfAlgebra k H] [Field K] [Algebra k K]

/-- A convolution inverse can be evaluated at a field-valued point and
restricted to a subbialgebra. -/
private theorem restrict_inverse (i : A →ₐc[k] H) (p : H →ₐ[k] K)
    (f g : WithConv (H →ₐ[k] H)) (h : f * g = 1) :
    toConv ((p.comp f.ofConv).comp i.toAlgHom) *
      toConv ((p.comp g.ofConv).comp i.toAlgHom) = 1 := by
  apply WithConv.ext
  rw [← AlgHom.convMul_comp_bialgHom_distrib (toConv (p.comp f.ofConv))
    (toConv (p.comp g.ofConv)) i, ← AlgHom.comp_convMul_distrib, h]
  apply AlgHom.ext
  intro a
  change p (algebraMap k H (Coalgebra.counit (i a))) = algebraMap k K (Coalgebra.counit a)
  rw [AlgHom.commutes, CoalgHomClass.counit_comp_apply]

/-- Every nilpotent in a finite-type subbialgebra of a commutative Hopf algebra
vanishes on a neighborhood of every point coming from the ambient algebra. -/
theorem exists_annihilator_at_point [Algebra.FiniteType k A] [CharZero k]
    (i : A →ₐc[k] H) (p : H →ₐ[k] K) {x : A} (hx : IsNilpotent x) :
    ∃ a : A, a*x = 0 ∧ p (i a) ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let e := toConv (AlgHom.id k H)
  let s := toConv (HopfAlgebra.antipodeAlgHom k H)
  exact exists_not_vanishing _ _
    (restrict_inverse i p e s AlgHom.id_antipode_cancel)
    (restrict_inverse i p s e AlgHom.antipode_id_cancel) hx

end HopfReduction

/-- EGNO Corollary 5.10.5 (Cartier). Over any field of characteristic zero a
commutative Hopf algebra has no nonzero nilpotent elements. The algebra need
not be finitely generated, and the field need not be algebraically closed. -/
theorem commutativeHopfAlgebra_isReduced (k H : Type*) [Field k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] : IsReduced H := by
  rw [isReduced_iff]
  intro x hx
  by_contra hne
  let J : Ideal H := LinearMap.ker (LinearMap.mulRight H x)
  have hp : J ≠ ⊤ := by
    intro h
    have h1 : (1 : H) ∈ J := h ▸ Submodule.mem_top
    exact hne (by simpa using (show (1 : H) * x = 0 from h1))
  obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal J hp
  let := Ideal.Quotient.field m
  let p := Ideal.Quotient.mkₐ k m
  obtain ⟨A, c, b, hf, i, hi, y, hy⟩ := HopfReduction.exists_finiteType_subbialgebra k x
  have hnil : IsNilpotent y := by
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, hi (by rw [map_pow, hy, hn, map_zero])⟩
  obtain ⟨a, ha, hpa⟩ := HopfReduction.exists_annihilator_at_point i p hnil
  apply hpa
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply le
  change i a * x = 0
  rw [← hy, ← map_mul, ha, map_zero]

end CatLib
