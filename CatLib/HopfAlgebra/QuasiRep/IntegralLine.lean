/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:15:32 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Dual
public import CatLib.TensorCategory.FiniteTensor

/-! # The integral line of an augmented Frobenius algebra (EGNO 6.5.3)

Under a left Frobenius isomorphism the image of a left integral is
determined by its value at 1. The antipode transports the resulting line
to the right integral line. We allow arbitrary augmentations throughout.
-/

@[expose] public section
noncomputable section
namespace CatLib

variable {k H : Type*} [Field k] [Ring H] [Algebra k H] (ε : H →ₐ[k] k)
    (e : H ≃ₗ[k] Module.Dual k H) (he : ∀ a b c : H, e (a * b) c = e b (c * a))

include he in
/-- The inverse image of the augmentation is a left integral. -/
theorem frobenius_mem_leftIntegrals : e.symm ε.toLinearMap ∈ leftIntegrals ε := by
  intro x
  apply e.injective
  ext y
  rw [he, e.apply_symm_apply, map_smul, e.apply_symm_apply]
  simp [mul_comm]

include he in
/-- Every left integral gives a multiple of the augmentation. -/
theorem frobenius_apply_leftIntegral {t : H} (ht : t ∈ leftIntegrals ε) :
    e t = e t 1 • ε.toLinearMap := by
  ext x
  have h := he x t 1
  rw [ht x, one_mul, map_smul] at h
  simpa [mul_comm] using h.symm

include he in
/-- Uniqueness up to scale, for any augmented Frobenius algebra. -/
theorem finrank_leftIntegrals_of_frobenius : Module.finrank k (leftIntegrals ε) = 1 := by
  let t : leftIntegrals ε := ⟨_, frobenius_mem_leftIntegrals ε e he⟩
  have et : e t = ε.toLinearMap := e.apply_symm_apply _
  have ht : t ≠ 0 := by
    intro h
    have := congrArg (fun f : Module.Dual k H => f 1) et
    simp [h] at this
  apply (finrank_eq_one_iff_of_nonzero' t ht).mpr
  intro u
  refine ⟨e u 1, Subtype.ext (e.injective ?_)⟩
  change e (e u 1 • (t : H)) = e u
  rw [map_smul, et]
  exact (frobenius_apply_leftIntegral ε e he u.property).symm

namespace QuasiAntipode
open QuasiBialgebra
variable {Q : QuasiBialgebra k H} (s : QuasiAntipode Q) (hs : Function.Bijective s.S)

/-- Pulling a character through the antipode again gives a character. -/
def pullbackCharacter : H →ₐ[k] k :=
  (ε.fromOpposite fun _ _ => Commute.all _ _).comp s.S

include hs in
/-- The antipode exchanges the two multiplication rules. -/
theorem mem_leftIntegrals_iff_antipode {t : H} :
    t ∈ leftIntegrals (s.pullbackCharacter ε) ↔
      unopAntipode s.S t ∈ rightIntegrals ε := by
  have bij : Function.Bijective (unopAntipode s.S) :=
    (MulOpposite.opLinearEquiv k).symm.bijective.comp hs
  have mul (x : H) : unopAntipode s.S (x * t) = unopAntipode s.S t * unopAntipode s.S x :=
    congrArg MulOpposite.unop (map_mul s.S x t)
  constructor
  · intro ht y
    obtain ⟨x, rfl⟩ := bij.surjective y
    rw [← mul, ht x, map_smul]
    rfl
  · intro ht x
    apply bij.injective
    rw [mul, map_smul, ht]
    rfl

/-- Transport of integral spaces under a bijective antipode. -/
def integralEquiv : leftIntegrals (s.pullbackCharacter ε) ≃ₗ[k] rightIntegrals ε :=
  let f : leftIntegrals (s.pullbackCharacter ε) →ₗ[k] rightIntegrals ε :=
    ((unopAntipode s.S).comp (leftIntegrals (s.pullbackCharacter ε)).subtype).codRestrict _
      fun t => (s.mem_leftIntegrals_iff_antipode ε hs).mp t.property
  LinearEquiv.ofBijective f (by
    have bij : Function.Bijective (unopAntipode s.S) :=
      (MulOpposite.opLinearEquiv k).symm.bijective.comp hs
    constructor
    · intro t u h
      exact Subtype.ext (bij.injective (congrArg Subtype.val h))
    · intro u
      obtain ⟨t, ht⟩ := bij.surjective u
      exact ⟨⟨t, (s.mem_leftIntegrals_iff_antipode ε hs).mpr (ht.symm ▸ u.property)⟩,
        Subtype.ext ht⟩)

end QuasiAntipode
end CatLib
