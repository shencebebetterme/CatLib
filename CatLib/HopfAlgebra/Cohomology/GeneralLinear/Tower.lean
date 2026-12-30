/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology cc485809, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Cohomology.Change
public import CatLib.HopfAlgebra.Cohomology.Eval
public import CatLib.HopfAlgebra.Cohomology.GeneralLinear.FrobeniusKernel
public import CatLib.HopfAlgebra.Cohomology.HeightOne.Distribution
public import CatLib.HopfAlgebra.Cohomology.Step.Step
public import CatLib.HopfAlgebra.Cohomology.SemisimpleClasses

@[expose] public section

/-!
# The tower of Frobenius kernels

The group algebra of level zero is the field.  That of level `r + 1` is an extension of that of
level `r` by that of level one, so the step theorem gives finite cohomology on every level once
some powers of the classes of the central family extend to all levels.

## Main statements

* `HopfCohomology.GeneralLinear.hasFiniteCohomology_distribution_zero`: level
  zero.
* `HopfCohomology.GeneralLinear.hasFiniteCohomology_distribution_of_classes`: all
  levels, given the classes.
-/

noncomputable section

namespace CatLib.HopfCohomology.GeneralLinear

universe u

open CategoryTheory Abelian
open scoped ModuleCat

variable (k : Type u) [Field k] (ι : Type) [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
  [CharP k p]

/-- The group algebra of level zero has finite cohomology. -/
theorem hasFiniteCohomology_distribution_zero :
    HasFiniteCohomology k (Distribution k ι p 0) := by
  let ε := Bialgebra.counitAlgHom k (Distribution k ι p 0)
  have hsurj : Function.Surjective ε := fun c => ⟨algebraMap k _ c, ε.commutes c⟩
  have hinj : Function.Injective ε := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ε.toLinearMap) ?_).2 hsurj
    rw [finrank_distribution, pow_zero, one_pow, Module.finrank_self]
  let e := (AlgEquiv.ofBijective ε ⟨hinj, hsurj⟩).symm.toRingEquiv
  have : IsSemisimpleRing (Distribution k ι p 0) := e.isSemisimpleRing
  exact hasFiniteCohomology_of_isSemisimpleRing

variable {k ι p}

/-- **The induction along the tower**: finite cohomology on every level, from classes on the levels
that restrict on level one to multiples of powers of the classes of the central family. -/
theorem hasFiniteCohomology_distribution_of_classes
    (hclass : ∀ (r : ℕ) (w : ι × ι), ∃ (c : EvenClass k (Distribution k ι p (r + 1))) (m : ℕ)
      (a : k), 0 < m ∧ 0 < c.degree ∧
        (glMemberClass (isQuotientBy_envelopingToDistribution (k := k) (ι := ι) (p := p))
          w).element ^ m =
          a • (c.comap (Distribution.inclusion k ι p r.succ_pos)).element) :
    ∀ r, HasFiniteCohomology k (Distribution k ι p r)
  | 0 => hasFiniteCohomology_distribution_zero k ι p
  | r + 1 => by
    choose c m a hm hdeg hpow using hclass r
    let e := Fintype.equivFin (ι × ι)
    refine hasFiniteCohomology_of_extension (Distribution.frobenius k ι p r)
      (Distribution.frobenius_surjective r) (Distribution.inclusion k ι p r.succ_pos)
      (Distribution.inclusion_injective _)
      (fun h hh => (Distribution.ker_frobenius r).le (RingHom.mem_ker.2 hh))
      (Distribution.frobenius_inclusion r) (hasFiniteCohomology_distribution_of_classes hclass r)
      (c ∘ e.symm) (fun i => hdeg (e.symm i)) fun W _ => ?_
    exact IsFiniteOver.of_pow
      (fun w => ⟨e w, m w, a w, hm w, by
        simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hpow w⟩)
      (isFiniteOver_memberClass W)

end CatLib.HopfCohomology.GeneralLinear
