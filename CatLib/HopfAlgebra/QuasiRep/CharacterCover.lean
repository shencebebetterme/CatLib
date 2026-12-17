/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:17:49 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.IntegralCharacter
public import CatLib.HopfAlgebra.FiniteModuleRep.RestrictionExact
public import CatLib.TensorCategory.Distinguished.Basic

/-! # A projective cover containing the augmentation line (EGNO 6.5.5)

Write P as a summand of the regular module. A nonzero invariant vector in P
becomes a left integral I. Right multiplication by the idempotent projecting
onto P fixes I, so the integral character is nonzero on P. Thus P covers
that character. The argument works for any finite-dimensional augmented
algebra whose left integral space is one-dimensional.
-/

@[expose] public section
namespace CatLib.FiniteModuleRep

open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]
    {P D : FiniteModuleRep k H}

/-- A nonzero intertwiner is nonzero on some vector. -/
theorem exists_vector_of_ne_zero {f : P ⟶ D} (hf : f ≠ 0) :
    ∃ x : P.V, f.hom.hom x ≠ 0 := by
  by_contra! h
  exact hf (hom_ext (ModuleCat.hom_ext (LinearMap.ext h)))

variable [FiniteDimensional k H] [Simple D] {q : P ⟶ D} (hq : IsProjectiveCover q)

include hq in
/-- A projective cover of a simple representation has a cyclic generator p.
In the coordinates of the regular module, its orbit map admits a linear
section j commuting with left multiplication. -/
theorem exists_cyclic_section :
    ∃ (p : P.V) (j : P.V →ₗ[k] H), (∀ a v, j (P.ρ a v) = a * j v) ∧
      ∀ v, P.ρ (j v) p = v := by
  let := finiteAbelianOfLarge k H
  have := hq.epi
  have := hq.projective
  obtain ⟨p, hp⟩ := exists_vector_of_ne_zero
    (show q ≠ 0 from fun z => Simple.not_isZero D (IsZero.of_epi_eq_zero q z))
  obtain ⟨R, r, hr⟩ := exists_bijective_eval k H
  let f : R ⟶ P := fromRegularEval hr p
  have hf (a : H) : f.hom.hom (R.eval r a) = P.ρ a p := fromRegularEval_apply hr p a
  have : Epi (f ≫ q) := by
    apply epi_of_nonzero_to_simple
    intro zero
    have h := congrArg (fun t : R ⟶ D => t.hom.hom (R.eval r 1)) zero
    change q.hom.hom (f.hom.hom (R.eval r 1)) = 0 at h
    rw [hf, map_one] at h
    exact hp h
  have := hq.epi_of_comp k f
  obtain ⟨i, hi⟩ := Projective.factors (𝟙 P) f
  let e := LinearEquiv.ofBijective (R.eval r) hr
  let j := e.symm.toLinearMap.comp i.hom.hom
  have section_eq (v : P.V) : R.eval r (j v) = i.hom.hom v := e.apply_symm_apply _
  refine ⟨p, j, fun a v => hr.injective ?_, fun v => ?_⟩
  · rw [section_eq, i.comm, show R.eval r (a * j v) = R.ρ a (R.eval r (j v)) by simp, section_eq]
  · rw [← hf, section_eq]
    exact congrArg (fun t : P ⟶ P => t.hom.hom v) hi

include hq in
/-- An invariant line in a projective cover detects its top as the integral character. -/
theorem cover_integralCharacter (ε : H →ₐ[k] k)
    (h : Module.finrank k (leftIntegrals ε) = 1)
    (u : ofCharacter ε ⟶ P) (hu : u ≠ 0) :
    ∃ π : P ⟶ ofCharacter (integralCharacter ε h), IsProjectiveCover π := by
  let := finiteAbelianOfLarge k H
  have := hq.projective
  obtain ⟨p, j, hj, hjp⟩ := exists_cyclic_section hq
  obtain ⟨r, hr⟩ := exists_vector_of_ne_zero hu
  let I := j (u.hom.hom r)
  have nz : I ≠ 0 := by
    intro z
    have eq : P.ρ I p = u.hom.hom r := hjp _
    rw [z, map_zero] at eq
    exact hr eq.symm
  have mem : I ∈ leftIntegrals ε := by
    intro a
    change a * j (u.hom.hom r) = ε a • j (u.hom.hom r)
    rw [← hj, ← u.comm]
    change j (u.hom.hom (ε a • r)) = _
    rw [map_smul, map_smul]
  let α := integralCharacter ε h
  let π : P ⟶ ofCharacter α :=
    { hom := ModuleCat.ofHom (α.toLinearMap.comp j)
      comm := fun a v => by
        change α (j (P.ρ a v)) = α a * α (j v)
        rw [hj, map_mul] }
  have hπ : π ≠ 0 := by
    intro z
    have zero : α (j p) = 0 := congrArg (fun t : P ⟶ ofCharacter α => t.hom.hom p) z
    have eq : I * j p = α (j p) • I := mul_eq_integralCharacter_smul ε h I mem _
    rw [zero, zero_smul, ← hj, show P.ρ I p = u.hom.hom r from hjp _] at eq
    exact nz eq
  have := epi_of_nonzero_to_simple hπ
  exact ⟨π, isProjectiveCover_of_indecomposable k (hq.indecomposable k) π⟩

end CatLib.FiniteModuleRep
