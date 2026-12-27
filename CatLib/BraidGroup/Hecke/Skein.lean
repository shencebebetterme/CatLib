/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Homfly/SkeinAlgebra, Lemmas/Homfly/BraidQuot, Hecke/BraidQuotient.
-/
module

public import CatLib.BraidGroup.Hecke.Representation
public import CatLib.BraidGroup.Hecke.Rescale
public import CatLib.BraidGroup.Words
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.RingQuot
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-!
# The HOMFLY skein algebra of braids

For a commutative ring `R`, scalars `t x : R` with `t` invertible and a number `k` of strands,
`CatLib.Homfly.SkeinAlgebra R t x k` is the group algebra of the braid group on `k` strands over `R`
modulo the HOMFLY skein relation `t • σ_i - t⁻¹ • σ_i⁻¹ = x • 1` for every Artin generator.  Its
elements are linear combinations of braids, with all strands running the same way, and the product
is the product of braids.  The inverse `t⁻¹` is written `Ring.inverse t`; over a field it is the
inverse of the field.

## Main definitions

* `CatLib.Homfly.skeinRel R t x k`: the skein relation on the group algebra of the braid group.
* `CatLib.Homfly.SkeinAlgebra R t x k`: the quotient algebra.
* `CatLib.Homfly.SkeinAlgebra.ofBraid t x`: the class of a braid.
-/

noncomputable section

namespace CatLib.Homfly

/-- The HOMFLY skein relation on formal linear combinations of braids on `k` strands: for each
Artin generator `σ i` it relates `t • σ_i - t⁻¹ • σ_i⁻¹` to `x • 1`, with `t⁻¹` the inverse
`Ring.inverse t` of `t` in the coefficient ring.  Here `σ i` is a positive crossing, its inverse
the negative crossing, and the trivial braid `1` the smoothing of either. -/
def skeinRel (R : Type*) [CommRing R] (t x : R) (k : ℕ) :
    MonoidAlgebra R (CatLib.ArtinBraid.GroupOn k) → MonoidAlgebra R (CatLib.ArtinBraid.GroupOn k) → Prop :=
  fun u v => ∃ i : Fin (k - 1),
    u = t • MonoidAlgebra.of R (CatLib.ArtinBraid.GroupOn k) (CatLib.ArtinBraid.GroupOn.σ i) -
        Ring.inverse t • MonoidAlgebra.of R (CatLib.ArtinBraid.GroupOn k) (CatLib.ArtinBraid.GroupOn.σ i)⁻¹ ∧
    v = x • MonoidAlgebra.of R (CatLib.ArtinBraid.GroupOn k) 1

end CatLib.Homfly

/-- The HOMFLY skein algebra on `k` strands, all running the same way, over a commutative
coefficient ring `R` and with parameters `t x : R`, `t` invertible, in its presentation by braids:
the quotient of the group algebra of the braid group `B_k` over `R` by the two-sided ideal that
imposes the skein relation `t • σ_i - t⁻¹ • σ_i⁻¹ = x • 1` on every Artin generator `σ i`, with
`t⁻¹ = Ring.inverse t`.  Its elements are linear combinations of classes of braids and its product
is the product of braids.  For the ring of integer Laurent polynomials in three variables
`x₀, v, z` as `R`, `t = x₀⁻¹` and `x = z`, it is the algebra `H_n` of the source over its
coefficient ring; the variable `v` does not enter the relations.  Fields, such as the complex
numbers with numerical parameters, are further instances.

Convention: the skein algebra is taken in the cited presentation by braids, over any commutative ring, with Jones's parameters: the cited relation `x⁻¹ σ_i - x σ_i⁻¹ = z` is ours with `t = x⁻¹` and our `x = z`; `σ i` is the positive crossing; for `t` not invertible, outside the sources' range, `t⁻¹` is `0`.

See more: aiston-morton-idempotents-hecke p.4
See more: aiston-morton-idempotents-hecke p.5 -/
def CatLib.Homfly.SkeinAlgebra (R : Type*) [CommRing R] (t x : R) (k : ℕ) : Type _ :=
  RingQuot (CatLib.Homfly.skeinRel R t x k)
deriving Ring, Algebra R

namespace CatLib.Homfly

namespace SkeinAlgebra

variable {R : Type*} [CommRing R] (t x : R) {k : ℕ}

/-- The class of a braid in the skein algebra, as a homomorphism of monoids from the braid group
to the multiplicative monoid of the skein algebra. -/
def ofBraid : CatLib.ArtinBraid.GroupOn k →* SkeinAlgebra R t x k :=
  (RingQuot.mkAlgHom R (skeinRel R t x k)).toMonoidHom.comp
    (MonoidAlgebra.of R (CatLib.ArtinBraid.GroupOn k))

end SkeinAlgebra

end CatLib.Homfly

end

namespace CatLib.Homfly.SkeinAlgebra

open CatLib.ArtinBraid

variable {K : Type*} [Field K] (t x : K) {n : ℕ}

/-- Over a field the skein relation at a positive crossing. -/
theorem ofBraid_skein (i : Fin (n - 1)) :
    t • ofBraid t x (generator n i) - t⁻¹ • ofBraid t x (generator n i)⁻¹ =
      x • (1 : SkeinAlgebra K t x n) := by
  have h := RingQuot.mkAlgHom_rel K
    (show skeinRel K t x n _ _ from ⟨i, rfl, rfl⟩)
  rw [map_sub, map_smul, map_smul, map_smul, map_one, map_one, Ring.inverse_eq_inv] at h
  exact h

variable {A : Type*} [Ring A] [Algebra K A]

/-- The skein and quadratic relations on a braid representation are equivalent for nonzero
`t`. Multiplication by a crossing cancels the negative crossing in the skein relation. -/
theorem skein_iff_quadratic (ht : t ≠ 0) (f : GroupOn n →* A) (i : Fin (n - 1)) :
    t • f (generator n i) - t⁻¹ • f (generator n i)⁻¹ = x • (1 : A) ↔
      f (generator n i) * f (generator n i) =
        (x * t⁻¹) • f (generator n i) + algebraMap K A (t⁻¹ * t⁻¹) := by
  have inj : Function.Injective (fun y : A => t⁻¹ • (y * f (generator n i))) := by
    intro y z hyz
    have h := congrArg (fun w : A => t • w * f (generator n i)⁻¹) hyz
    simpa only [smul_smul, mul_inv_cancel₀ ht, one_smul, mul_assoc,
      ← map_mul, mul_inv_cancel, map_one, mul_one] using h
  rw [← inj.eq_iff]
  simp only [sub_mul, smul_mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul,
    smul_sub, smul_smul, inv_mul_cancel₀ ht, one_smul]
  rw [map_mul, sub_eq_iff_eq_add, mul_comm t⁻¹ x, Algebra.algebraMap_eq_smul_one]

/-- The linear extension of a braid representation respecting the skein relation. -/
noncomputable def lift (f : GroupOn n →* A)
    (hf : ∀ i, t • f (generator n i) - t⁻¹ • f (generator n i)⁻¹ = x • (1 : A)) :
    SkeinAlgebra K t x n →ₐ[K] A :=
  RingQuot.liftAlgHom K ⟨MonoidAlgebra.lift K A (GroupOn n) f, by
    rintro _ _ ⟨i, rfl, rfl⟩
    simp only [map_sub, map_smul, MonoidAlgebra.lift_of, Ring.inverse_eq_inv, map_one]
    exact hf i⟩

@[simp] theorem lift_ofBraid (f : GroupOn n →* A) (hf) (b : GroupOn n) :
    lift t x f hf (ofBraid t x b) = f b := by
  change RingQuot.liftAlgHom K _ (RingQuot.mkAlgHom K _ (MonoidAlgebra.of K _ b)) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, MonoidAlgebra.lift_of]

@[ext] theorem algHom_ext {f g : SkeinAlgebra K t x n →ₐ[K] A}
    (h : ∀ b : GroupOn n, f (ofBraid t x b) = g (ofBraid t x b)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply (MonoidAlgebra.lift K A (GroupOn n)).symm.injective
  exact MonoidHom.ext h

/-- Use the universal property of the quadratic Hecke representation to identify the
HOMFLY skein quotient. -/
noncomputable def heckeEquiv (ht : t ≠ 0) (n : ℕ) :
    HeckeAlgebra K (x * t⁻¹) (t⁻¹ * t⁻¹) n ≃ₐ[K] SkeinAlgebra K t x n := by
  letI : Invertible (t⁻¹ * t⁻¹) := invertibleOfNonzero (by exact mul_ne_zero (inv_ne_zero ht) (inv_ne_zero ht))
  let a := x * t⁻¹
  let b := t⁻¹ * t⁻¹
  let F := HeckeAlgebra.liftBraid a b (ofBraid t x (k := n))
    (fun i => (skein_iff_quadratic t x ht _ i).mp (ofBraid_skein t x i))
  let G := lift t x (HeckeAlgebra.braid a b n)
    (fun i => (skein_iff_quadratic t x ht _ i).mpr (by
      rw [HeckeAlgebra.braid_generator, HeckeAlgebra.T_mul_self]))
  refine AlgEquiv.ofAlgHom F G ?_ ?_
  · refine algHom_ext t x fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    simp [F, G]
  · refine HeckeAlgebra.algHom_ext a b fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    simp [F, G]

end CatLib.Homfly.SkeinAlgebra

/-!
# The Hecke algebra as a quotient of the algebra of braids

For a complex number `A`, the Hecke algebra `H_n` of type `A` is the algebra of formal complex
linear combinations of braids on `n` strands modulo the relation
`A σ_i - A⁻¹ σ_i⁻¹ = (A² - A⁻²) · 1` at every crossing.

## Main definitions

* `CatLib.Hecke.BraidQuotient A n`: the algebra `H_n`.
* `CatLib.Hecke.BraidQuotient.ofBraid A`: the class of a braid in it.
-/

noncomputable section

namespace CatLib.Hecke

/-- The Hecke algebra `H_n` of type `A` for a complex number `A`: the complex vector space of
formal linear combinations of braids on `n` strands, with the product that extends the product
of braids, modulo the two-sided ideal generated by the elements
`A σ_i - A⁻¹ σ_i⁻¹ - (A² - A⁻²) · 1`, one for each Artin generator `σ_i`.  In the quotient the
relation holds at every crossing of every braid, with `σ_i` the positive crossing, `σ_i⁻¹` the
opposite crossing and the trivial braid the two uncrossed strands.

Convention: `σ i` is the crossing that the relation multiplies by `A`; for `A = 0`, outside the source's range, `A⁻¹` is `0` and no relation is imposed; for `n = 0` the algebra is `ℂ`, as for `n = 1`.

See more: ohtsuki-problems-invariants p.96
See more: ohtsuki-problems-invariants p.97
See more: ohtsuki-problems-invariants p.96 -/
abbrev BraidQuotient (A : ℂ) (n : ℕ) : Type :=
  CatLib.Homfly.SkeinAlgebra ℂ A (A ^ 2 - A⁻¹ ^ 2) n

end CatLib.Hecke

end
