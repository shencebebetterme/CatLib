/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:19:34 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Semisimple
public import CatLib.HopfAlgebra.QuasiRep.Dual
public import CatLib.TensorCategory.FiniteTensor
public import Mathlib.Tactic.TFAE

/-! # Maschke's criterion for quasi-Hopf algebras (EGNO 6.5.6)

A normalized integral projects any representation onto the vectors on
which the algebra acts by the counit. This lifts maps from the unit along
epimorphisms. By EGNO 4.2.13 the whole representation category is then
semisimple. In the converse direction, an integral with zero counit lies
in the Jacobson radical, even before imposing a quasi-Hopf structure.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory FiniteModuleRep
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]

/-- An integral with zero augmentation lies in the radical of the algebra.
Indeed, every left multiple of it has square zero. -/
theorem leftIntegral_mem_jacobson (ε : H →ₐ[k] k) {t : H} (ht : t ∈ leftIntegrals ε)
    (hz : ε t = 0) : t ∈ Ring.jacobson H := by
  rw [← Ideal.jacobson_bot]
  refine Ideal.mem_jacobson_iff.mpr fun a => ⟨1 - a * t, ?_⟩
  have sq : a * t * (a * t) = 0 := by
    rw [← mul_assoc, ht (a * t * a), map_mul, map_mul, hz, mul_zero, zero_mul, zero_smul]
  rw [Ideal.mem_bot, mul_assoc, sub_mul, one_mul, sq, sub_zero, add_sub_cancel, sub_self]

/-- A nonzero left integral in any semisimple augmented algebra has
nonzero augmentation. -/
theorem counit_ne_zero_of_isSemisimpleRing (ε : H →ₐ[k] k) [IsSemisimpleRing H]
    {t : H} (ht : t ∈ leftIntegrals ε) (nz : t ≠ 0) : ε t ≠ 0 := by
  intro hz
  have h := leftIntegral_mem_jacobson ε ht hz
  rw [IsSemisimpleRing.jacobson_eq_bot, Ideal.mem_bot] at h
  exact nz h

/-- The complement of the idempotent generating the augmentation ideal
is a normalized integral in any semisimple augmented algebra. -/
theorem exists_normalized_leftIntegral_of_isSemisimpleRing (ε : H →ₐ[k] k)
    [IsSemisimpleRing H] : ∃ t ∈ leftIntegrals ε, ε t = 1 := by
  obtain ⟨e, he, hker⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (RingHom.ker ε)
  have zero : ε e = 0 := by
    apply RingHom.mem_ker.mp
    rw [hker]
    exact Ideal.subset_span rfl
  refine ⟨1 - e, ?_, by rw [map_sub, map_one, zero, sub_zero]⟩
  intro a
  have mem : a - algebraMap k H (ε a) ∈ RingHom.ker ε := by
    rw [RingHom.mem_ker, map_sub, ε.commutes]
    exact sub_self _
  rw [hker] at mem
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp mem
  rw [Algebra.smul_def, ← sub_eq_zero, ← sub_mul, ← hb, mul_assoc, mul_sub, mul_one,
    he.eq, sub_self, mul_zero]

namespace QuasiBialgebra
variable {Q : QuasiBialgebra k H}

/-- A normalized left integral lifts the unit into the source of any
epimorphism by projecting an arbitrary preimage to an invariant vector. -/
theorem projective_unit_of_normalized_integral {t : H} (ht : t ∈ leftIntegrals Q.counit)
    (norm : Q.counit t = 1) : Projective Q.unit := by
  constructor
  intro X Y f p ep
  have epi := (forget k H).map_epi p
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective ((forget k H).map p)).mp epi
    (f.hom.hom (1 : k))
  change p.hom.hom x = f.hom.hom (1 : k) at hx
  let y := X.ρ t x
  have inv (a : H) : X.ρ a y = Q.counit a • y := by
    change X.ρ a (X.ρ t x) = Q.counit a • X.ρ t x
    rw [← Module.End.mul_apply, ← map_mul, ht a, map_smul]
    rfl
  let g : Q.unit ⟶ X := {
    hom := ModuleCat.ofHom (LinearMap.toSpanSingleton k X.V y)
    comm := fun a (r : k) => by
      change (Q.counit a * (r : k)) • y = X.ρ a ((r : k) • y)
      rw [map_smul, inv, mul_smul, smul_comm] }
  have py : p.hom.hom y = f.hom.hom (1 : k) := by
    unfold y
    rw [p.comm, hx, ← f.comm]
    exact congrArg f.hom.hom (by change Q.counit t * (1 : k) = 1; rw [norm, one_mul])
  refine ⟨g, hom_ext (ModuleCat.hom_ext (LinearMap.ext fun (r : k) => ?_))⟩
  change p.hom.hom (r • y) = f.hom.hom r
  rw [map_smul, py, ← map_smul]
  exact congrArg f.hom.hom (mul_one r)

namespace IsQuasiHopf

variable (h : Q.IsQuasiHopf)
include h

/-- EGNO 4.2.13 turns the invariant-vector lifting property into
semisimplicity. No algebraic closure or dimension bound is needed here. -/
theorem semisimple_rep_of_counit_ne_zero {t : H} (ht : t ∈ leftIntegrals Q.counit)
    (nz : Q.counit t ≠ 0) : ∀ X : FiniteModuleRep k H, IsFiniteSemisimple X := by
  obtain ⟨s, hs⟩ := h
  let := Q.monoidalCategory
  let := Q.monoidalPreadditive
  let := Q.ringCategory
  let := s.rightRigidCategory
  apply (projective_unit_iff_semisimple k).mp
  exact projective_unit_of_normalized_integral
    ((leftIntegrals Q.counit).smul_mem (Q.counit t)⁻¹ ht) (by simp [nz])

variable [FiniteDimensional k H]

/-- EGNO 6.5.6 (i)–(ii). The assumption that the chosen integral is
nonzero is necessary, but algebraic closure is not. -/
theorem semisimple_iff_counit_ne_zero {t : H} (ht : t ∈ leftIntegrals Q.counit)
    (nz : t ≠ 0) : IsSemisimpleRing H ↔ Q.counit t ≠ 0 :=
  ⟨fun _ => counit_ne_zero_of_isSemisimpleRing _ ht nz, fun hn =>
    isSemisimpleRing_of_semisimple k H (h.semisimple_rep_of_counit_ne_zero ht hn)⟩

/-- EGNO 6.5.6. The fourth formulation requires a *nonzero* normalizing
scalar, so the zero multiple cannot witness idempotence. -/
theorem semisimple_tfae {t : H} (ht : t ∈ leftIntegrals Q.counit) (nz : t ≠ 0) :
    List.TFAE [IsSemisimpleRing H, Q.counit t ≠ 0, t ^ 2 ≠ 0,
      ∃ a : k, a ≠ 0 ∧ IsIdempotentElem (a • t)] := by
  tfae_have 1 ↔ 2 := h.semisimple_iff_counit_ne_zero ht nz
  tfae_have 3 ↔ 2 := integral_sq_ne_zero_iff _ ht nz
  tfae_have 2 → 4 := fun ne =>
    ⟨_, inv_ne_zero ne, normalized_integral_idempotent _ ht ne⟩
  tfae_have 4 → 3 := by
    rintro ⟨a, na, ha⟩ zero
    apply smul_ne_zero na nz
    rw [← ha.eq, smul_mul_assoc, mul_smul_comm, ← pow_two, zero, smul_zero, smul_zero]
  tfae_finish

/-- The ring and finite representation category formulations of
semisimplicity agree over an arbitrary field. -/
theorem semisimple_iff_rep :
    IsSemisimpleRing H ↔ ∀ X : FiniteModuleRep k H, IsFiniteSemisimple X := by
  refine ⟨fun ss => ?_, isSemisimpleRing_of_semisimple k H⟩
  obtain ⟨t, ht, norm⟩ := exists_normalized_leftIntegral_of_isSemisimpleRing Q.counit
  exact h.semisimple_rep_of_counit_ne_zero ht (norm ▸ one_ne_zero)

end IsQuasiHopf
end QuasiBialgebra
end CatLib
