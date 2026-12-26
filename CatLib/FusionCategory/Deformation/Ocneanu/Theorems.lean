/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.Deformation.Main
public import CatLib.CategoryTheory.Monoidal.GrothendieckFunctor

@[expose] public section
open CatLib
/-!
# Proof of Ocneanu rigidity
-/

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

universe w v u x y

/-- Ocneanu rigidity in the form for `ℤ₊`-rings: formal deformations of a multifusion category
are trivial, and only finitely many multifusion categories have a given Grothendieck ring with
its basis of simple classes.

Route: EGNO prove Theorem 9.1.4 from Theorem 9.1.3, the vanishing of the Davydov–Yetter
cohomology of a multifusion category. Theorem 9.1.3 in degree three is
`CatLib.TensorCategory.Ocneanu.exists_gauge_of_isCocycle`: every first-order change of the constraints
satisfying the linearised pentagon and triangle comes from a first-order gauge. The contracting
homotopy (9.2) of the proof of EGNO Theorem 9.1.3 is
`CatLib.TensorCategory.Ocneanu.AveragingData.exists_primitive`; the identity `x 1₁ ⊗ 1₂ = 1₁ ⊗ 1₂ x` on
which the computation of EGNO Proposition 9.1.1 rests is the sliding lemma
`CatLib.TensorCategory.Ocneanu.sum_smul_leftPartialTrace_tensor`; the convolution inverse of `u` (EGNO
Corollary 7.21.19) is replaced by `CatLib.TensorCategory.Ocneanu.exists_averagingData`, which rests on the
nonvanishing of the global dimension of a fusion category (EGNO Theorem 7.21.12) in the form
`CatLib.TensorCategory.sum_endScalar_quantumTrace_mul_ne_zero`, applied to the diagonal components of the
multifusion category (`CatLib.TensorCategory.Ocneanu.AveragingData.classSum_chi_ne_zero`). First conjunct
(no deformations, a passage from the vanishing of the third cohomology that the source leaves
implicit): `CatLib.TensorCategory.Ocneanu.isEquivalent_trivial`, by the induction on the order
`CatLib.TensorCategory.FormalDeformation.isEquivalent_trivial_of_key`, which removes the first nonzero
coefficient of a deformation by a gauge. Second conjunct: the constraints form a subset
(`CatLib.TensorCategory.Ocneanu.Constraint`, `CatLib.TensorCategory.Ocneanu.Constraint.toChange_injective`) of the
finite-dimensional space `CatLib.TensorCategory.Ocneanu.Change` (`CatLib.TensorCategory.Ocneanu.Change.finite`), inside
the zero set of the polynomial map `CatLib.TensorCategory.Ocneanu.defect`
(`CatLib.TensorCategory.Ocneanu.isPolyMap_defect`), and the group of twists is the group of units of the
finite-dimensional algebra `CatLib.TensorCategory.Ocneanu.Gauge` (`CatLib.TensorCategory.Ocneanu.Gauge.finite`), acting
polynomially by `CatLib.TensorCategory.Ocneanu.gaugeAct` (`CatLib.TensorCategory.Ocneanu.isPolyMap_gaugeAct`,
`CatLib.TensorCategory.Ocneanu.exists_constraint_gaugeAct`); the identification of the tangent space with
the cocycles and of the image of the differential of the orbit map with the coboundaries, an
exercise in the source, is `CatLib.TensorCategory.Ocneanu.exists_hasPolyDeriv_defect`,
`CatLib.TensorCategory.Ocneanu.exists_hasPolyDeriv_gaugeAct` and, for the one inclusion that is needed (the
kernel of the first derivative lies in the image of the second),
`CatLib.TensorCategory.Ocneanu.exists_gauge_of_linearised`; the standard argument from algebraic geometry
that the orbits are open and finite in number is `PolyMap.finite_orbits_of_tangent_surjective`
on `OpenOrbit.exists_finset_forall_eq_comp`; together they give
`CatLib.TensorCategory.Ocneanu.exists_finset_constraint`, and the bound is `CatLib.TensorCategory.Ocneanu.exists_bound`.
Departures: the canonical Frobenius algebra of `C ⊠ Cᵒᵖ` and its Hochschild complex (EGNO
Proposition 7.22.7) are not used, the homotopy is a weighted sum of partial traces over the
simple objects written in `C` itself, and only degree three is proved; the unit constraints are
deformed too, so cocycles and gauges carry unit components, determined at the end by
`CatLib.TensorCategory.Ocneanu.exists_unit_of_triangle`; instead of inverting `u`, weights are chosen on the
simple objects, on each class of simple objects with one character of the endomorphisms of the
unit a constant multiple of their dimensions
(`CatLib.TensorCategory.Ocneanu.AveragingData.exists_isIso_zeta`); the constraints are taken on the tensor
product of one reference category with the given Grothendieck ring, to which every other such
category is transported (`CatLib.GrothendieckRing.exists_simpleClass_equiv_of_basis`,
`CatLib.TensorCategory.Ocneanu.exists_equivalence_of_simpleClass_equiv`,
`CatLib.TensorCategory.Ocneanu.exists_constraint_of_fullyFaithful`,
`CatLib.TensorCategory.Ocneanu.exists_constraint_of_simpleClass_equiv`), a step implicit in the source;
openness of orbits is proved through formal sections of the orbit map, Krull's intersection
theorem and Chevalley's theorem on the scheme of zeros of the pentagon and triangle equations,
without the radical (`OpenOrbit.exists_section`, `OpenOrbit.exists_annihilator_of_sections`,
`OpenOrbit.exists_forall_eq_comp_of_ne_zero`); the hypothesis that the ring is a `ℤ₊`-ring is
not used, and finiteness is stated by a bound. -/
theorem ocneanu_rigidity_zPlusRing_proved (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] :
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [MonoidalPreadditive C] [AdmitsMultifusion k C] (D : FormalDeformation C),
        D.IsEquivalent (FormalDeformation.trivial C)) ∧
      ∀ {ι : Type y} {R : Type x} [Ring R] (b : Module.Basis ι ℤ R), IsZPlusRing b →
        ∃ N : ℕ, ∀ (D : Fin (N + 1) → Type u) [∀ i, Category.{v} (D i)]
          [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]
          [∀ i, AdmitsMultifusion k (D i)],
          (∀ i, ∃ e : GrothendieckRing (D i) ≃+* R,
            e '' GrothendieckRing.simpleClasses (D i) = Set.range b) →
          ∃ i j, i ≠ j ∧ IsTensorEquivalent k (D i) (D j) :=
  ⟨fun C _ _ _ _ _ _ D => Ocneanu.isEquivalent_trivial k C D,
    fun b _ => Ocneanu.exists_bound k b⟩

/-- Ocneanu rigidity in the form for based rings: formal deformations of a multifusion category
are trivial, and only finitely many multifusion categories have a given Grothendieck ring with
its basis of simple classes.

Route: ENO deduce Theorem 2.28 from Theorem 2.27, the vanishing of the Yetter cohomology of a
multifusion category, by the deformation and orbit argument that EGNO write out in the proof of
Theorem 9.1.4. Theorem 2.27 in degree three is `CatLib.TensorCategory.Ocneanu.exists_gauge_of_isCocycle`:
every first-order change of the constraints satisfying the linearised pentagon and triangle
comes from a first-order gauge. Its proof here follows the book's proof of this vanishing (EGNO
Theorem 9.1.3) rather than the paper's. The contracting homotopy (9.2) of the proof of EGNO
Theorem 9.1.3 is `CatLib.TensorCategory.Ocneanu.AveragingData.exists_primitive`; the identity `x 1₁ ⊗ 1₂ =
1₁ ⊗ 1₂ x` on which the computation of EGNO Proposition 9.1.1 rests is the sliding lemma
`CatLib.TensorCategory.Ocneanu.sum_smul_leftPartialTrace_tensor`; the convolution inverse of `u` (EGNO
Corollary 7.21.19) is replaced by `CatLib.TensorCategory.Ocneanu.exists_averagingData`, which rests on the
nonvanishing of the global dimension of a fusion category (EGNO Theorem 7.21.12) in the form
`CatLib.TensorCategory.sum_endScalar_quantumTrace_mul_ne_zero`, applied to the diagonal components of the
multifusion category (`CatLib.TensorCategory.Ocneanu.AveragingData.classSum_chi_ne_zero`). First conjunct
(no deformations, a passage from the vanishing of the third cohomology that the source leaves
implicit): `CatLib.TensorCategory.Ocneanu.isEquivalent_trivial`, by the induction on the order
`CatLib.TensorCategory.FormalDeformation.isEquivalent_trivial_of_key`, which removes the first nonzero
coefficient of a deformation by a gauge. Second conjunct: the constraints form a subset
(`CatLib.TensorCategory.Ocneanu.Constraint`, `CatLib.TensorCategory.Ocneanu.Constraint.toChange_injective`) of the
finite-dimensional space `CatLib.TensorCategory.Ocneanu.Change` (`CatLib.TensorCategory.Ocneanu.Change.finite`), inside
the zero set of the polynomial map `CatLib.TensorCategory.Ocneanu.defect`
(`CatLib.TensorCategory.Ocneanu.isPolyMap_defect`), and the group of twists is the group of units of the
finite-dimensional algebra `CatLib.TensorCategory.Ocneanu.Gauge` (`CatLib.TensorCategory.Ocneanu.Gauge.finite`), acting
polynomially by `CatLib.TensorCategory.Ocneanu.gaugeAct` (`CatLib.TensorCategory.Ocneanu.isPolyMap_gaugeAct`,
`CatLib.TensorCategory.Ocneanu.exists_constraint_gaugeAct`); the identification of the tangent space with
the cocycles and of the image of the differential of the orbit map with the coboundaries, an
exercise in the source, is `CatLib.TensorCategory.Ocneanu.exists_hasPolyDeriv_defect`,
`CatLib.TensorCategory.Ocneanu.exists_hasPolyDeriv_gaugeAct` and, for the one inclusion that is needed (the
kernel of the first derivative lies in the image of the second),
`CatLib.TensorCategory.Ocneanu.exists_gauge_of_linearised`; the standard argument from algebraic geometry
that the orbits are open and finite in number is `PolyMap.finite_orbits_of_tangent_surjective`
on `OpenOrbit.exists_finset_forall_eq_comp`; together they give
`CatLib.TensorCategory.Ocneanu.exists_finset_constraint`, and the bound is `CatLib.TensorCategory.Ocneanu.exists_bound`.
Departures: the canonical Frobenius algebra of `C ⊠ Cᵒᵖ` and its Hochschild complex (EGNO
Proposition 7.22.7) are not used, the homotopy is a weighted sum of partial traces over the
simple objects written in `C` itself, and only degree three is proved; the unit constraints are
deformed too, so cocycles and gauges carry unit components, determined at the end by
`CatLib.TensorCategory.Ocneanu.exists_unit_of_triangle`; instead of inverting `u`, weights are chosen on the
simple objects, on each class of simple objects with one character of the endomorphisms of the
unit a constant multiple of their dimensions
(`CatLib.TensorCategory.Ocneanu.AveragingData.exists_isIso_zeta`); the constraints are taken on the tensor
product of one reference category with the given Grothendieck ring, to which every other such
category is transported (`CatLib.GrothendieckRing.exists_simpleClass_equiv_of_basis`,
`CatLib.TensorCategory.Ocneanu.exists_equivalence_of_simpleClass_equiv`,
`CatLib.TensorCategory.Ocneanu.exists_constraint_of_fullyFaithful`,
`CatLib.TensorCategory.Ocneanu.exists_constraint_of_simpleClass_equiv`), a step implicit in the source;
openness of orbits is proved through formal sections of the orbit map, Krull's intersection
theorem and Chevalley's theorem on the scheme of zeros of the pentagon and triangle equations,
without the radical (`OpenOrbit.exists_section`, `OpenOrbit.exists_annihilator_of_sections`,
`OpenOrbit.exists_forall_eq_comp_of_ne_zero`); the hypothesis that the ring is a based ring is
not used, and finiteness is stated by a bound. -/
theorem ocneanu_rigidity_basedRing_proved (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] :
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [MonoidalPreadditive C] [AdmitsMultifusion k C] (D : FormalDeformation C),
        D.IsEquivalent (FormalDeformation.trivial C)) ∧
      ∀ {ι : Type y} {R : Type x} [Ring R] (b : Module.Basis ι ℤ R), IsBasedRing b →
        ∃ N : ℕ, ∀ (D : Fin (N + 1) → Type u) [∀ i, Category.{v} (D i)]
          [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]
          [∀ i, AdmitsMultifusion k (D i)],
          (∀ i, ∃ e : GrothendieckRing (D i) ≃+* R,
            e '' GrothendieckRing.simpleClasses (D i) = Set.range b) →
          ∃ i j, i ≠ j ∧ IsTensorEquivalent k (D i) (D j) :=
  ⟨fun C _ _ _ _ _ _ D => Ocneanu.isEquivalent_trivial k C D,
    fun b _ => Ocneanu.exists_bound k b⟩

end CatLib.TensorCategory
