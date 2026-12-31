/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:04:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PermutationGauss

/-! # Embedding the residue of the vertical valuation with specified coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open Arrangement MvPolynomial
variable {J k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {ρ : G →* RingAut N}
variable {b : MvPolynomial J V} {D : Subring N} {x : N}

open IsLocalRing

theorem Gauss.algebraic [Finite G] (g : Gauss V W z) (gal : Over ρ (fixedField k z))
    (h : Stable ρ W.toSubring) :
    let _ := g.above.embed.toAlgebra
    Algebra.IsAlgebraic (fixedField (ResidueField V) (atResidue g.vars)) (ResidueField W) := by
  intro _
  let D := W.toSubring ⊓ invariants ρ
  let f := reduce (show D ≤ W.toSubring from inf_le_left)
  let T := fixedField (ResidueField V) (atResidue g.vars)
  have le : ∀ d : D, f d ∈ T := fun d => g.residual d.2.1 ((gal.fixed _).mp d.2.2)
  have : Finite h.action.range := Finite.of_surjective _ h.action.rangeRestrict_surjective
  constructor
  intro x
  obtain ⟨a,rfl⟩ := residue_surjective x
  have t : a.val ∈ integralRing D := h.integral inf_le_left rfl a.2
  have i : f.IsIntegralElem (residue W a) :=
    (RingHom.IsIntegralElem.of_map (f := Subring.inclusion (show D ≤ W.toSubring from inf_le_left))
      W.subtype_injective t).map (residue W)
  exact IsIntegral.isAlgebraic (R := T) (RingHom.IsIntegralElem.of_comp
    (f := f.codRestrict T le) (g := algebraMap T (ResidueField W)) i)

variable {A L B : Type} [Field A] [Field L] [Algebra A L] [Field B] [IsAlgClosed B]
    {y : J → L}

theorem embed_generators (a : AlgebraicIndependent A y) [Algebra.IsAlgebraic (fixedField A y) L]
    (f : MvPolynomial J A →+* B) (i : Injective f) :
    ∃ q : L →+* B, ∀ p : MvPolynomial J A, q (aeval y p) = f p := by
  let R := MvPolynomial J A
  let F := fixedField A y
  let t : FractionRing R →+* B := IsFractionRing.lift i
  let j := t.comp a.aevalEquivField.symm.toRingEquiv.toRingHom
  let _ := j.toAlgebra
  let e : L →ₐ[F] B := IsAlgClosed.lift
  refine ⟨e.toRingHom,fun p => ?_⟩
  let v := algebraMap R (FractionRing R) p
  have w : algebraMap F L (a.aevalEquivField v) = aeval y p :=
    a.aevalEquivField_algebraMap_apply_coe p
  rw [← w]
  exact (e.commutes _).trans ((congrArg t (a.aevalEquivField.symm_apply_apply v)).trans
    (IsFractionRing.lift_algebraMap i p))

variable {l : Type} [Field l] [Algebra l B]

theorem Gauss.embed [Finite G] (g : Gauss V W z) (gal : Over ρ (fixedField k z))
    (h : Stable ρ W.toSubring) (e : ResidueField V ≃+* l)
    {y : J → B} (t : AlgebraicIndependent l y) :
    ∃ q : ResidueField W →+* B, (∀ a, q (g.above.embed a) = algebraMap l B (e a)) ∧
      ∀ j, q (atResidue g.vars j) = y j := by
  let _ := g.above.embed.toAlgebra
  have := g.algebraic gal h
  let f := (aeval y : MvPolynomial J l →ₐ[l] B).toRingHom.comp (MvPolynomial.map e.toRingHom)
  have i : Injective f := (show Injective (aeval (R := l) y) from t).comp
    (MvPolynomial.map_injective e.toRingHom e.injective)
  obtain ⟨q,m⟩ := embed_generators ((g.above.gauss_iff g.vars).mp g) f i
  refine ⟨q,fun c => ?_,fun j => ?_⟩
  · have v := m (C c)
    rw [aeval_C] at v
    exact v.trans (by simp [f])
  have v := m (X j)
  rw [aeval_X] at v
  exact v.trans (by simp [f])

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
