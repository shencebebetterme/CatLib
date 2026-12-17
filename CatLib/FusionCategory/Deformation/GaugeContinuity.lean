/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:36:00 +08:00
-/
module

public import CatLib.AlgebraicGeometry.PointContinuity
public import CatLib.FusionCategory.Deformation.RecouplingRigidity

/-! # Regularity of fixed gauges on the associator scheme

Changing vertex bases by `g` acts by an automorphism on the scheme of
associators. Its pullback is defined over an arbitrary commutative ring
and the action formula holds for points in every test algebra. Over a
field, each gauge acts continuously in the Zariski topology.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §7.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CatLib.Affine

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    (N : Rules I M) (R : Type) [CommRing R]

/-- Pullback of regular functions along `A ↦ g • A`, computed by changing
vertex bases in the universal recoupling. -/
def gaugePullback (g : N.VertexGauge R) : N.AssociatorAlgebra R →ₐ[R] N.AssociatorAlgebra R :=
  (mapGauge (algebraMap R (N.AssociatorAlgebra R)) g • N.universalAssociator R).specialize R

theorem associatorAlgebraEquiv_gaugePullback (g : N.VertexGauge R) :
    N.associatorAlgebraEquiv R _ (N.gaugePullback R g) =
      mapGauge (algebraMap R (N.AssociatorAlgebra R)) g • N.universalAssociator R :=
  (N.associatorAlgebraEquiv R _).apply_symm_apply _

/-- The pullback represents the gauge action after any scalar extension `R → S`. -/
theorem associatorAlgebraEquiv_comp_gaugePullback {S : Type} [CommRing S] [Algebra R S]
    (g : N.VertexGauge R) (x : N.AssociatorAlgebra R →ₐ[R] S) :
    N.associatorAlgebraEquiv R S (x.comp (N.gaugePullback R g)) =
      mapGauge (algebraMap R S) g • N.associatorAlgebraEquiv R S x := by
  rw [associatorAlgebraEquiv_comp, associatorAlgebraEquiv_gaugePullback, Recoupling.map_smul]
  have h : mapGauge x.toRingHom (mapGauge (algebraMap R (N.AssociatorAlgebra R)) g) =
      mapGauge (algebraMap R S) g := by
    funext t
    exact Units.ext (Matrix.ext fun i j => x.commutes ((g t).val i j))
  rw [h]
  rfl

/-- Evaluation on an associator with coefficients in any `R`-algebra. -/
theorem specialize_comp_gaugePullback {S : Type} [CommRing S] [Algebra R S]
    (g : N.VertexGauge R) (A : N.Recoupling S) :
    (A.specialize R).comp (N.gaugePullback R g) =
      (mapGauge (algebraMap R S) g • A).specialize R := by
  apply (N.associatorAlgebraEquiv R S).injective
  have h (B : N.Recoupling S) : N.associatorAlgebraEquiv R S (B.specialize R) = B :=
    (N.associatorAlgebraEquiv R S).apply_symm_apply B
  rw [associatorAlgebraEquiv_comp_gaugePullback, h, h]

@[simp] theorem gaugePullback_one :
    N.gaugePullback R 1 = AlgHom.id R (N.AssociatorAlgebra R) := by
  apply (N.associatorAlgebraEquiv R _).injective
  rw [associatorAlgebraEquiv_gaugePullback, map_one, one_smul]
  rfl

/-- A product of gauges acts contravariantly on coordinates. -/
theorem gaugePullback_mul (g h : N.VertexGauge R) :
    N.gaugePullback R (g * h) = (N.gaugePullback R h).comp (N.gaugePullback R g) := by
  apply (N.associatorAlgebraEquiv R _).injective
  rw [associatorAlgebraEquiv_comp_gaugePullback, associatorAlgebraEquiv_gaugePullback,
    associatorAlgebraEquiv_gaugePullback, map_mul, mul_smul]

/-- The algebra automorphism of the associator coordinates induced by `g`. -/
def gaugeAutomorphism (g : N.VertexGauge R) :
    N.AssociatorAlgebra R ≃ₐ[R] N.AssociatorAlgebra R :=
  AlgEquiv.ofAlgHom (N.gaugePullback R g) (N.gaugePullback R g⁻¹)
    (by rw [← gaugePullback_mul, inv_mul_cancel, gaugePullback_one])
    (by rw [← gaugePullback_mul, mul_inv_cancel, gaugePullback_one])

/-- Every fixed normalized gauge acts continuously on the whole associator
locus, including points that do not yield rigid categories. -/
theorem continuous_gauge (k : Type) [Field k] (g : N.VertexGauge k) :
    @Continuous _ _ (pointTopology (recouplingChart N k).point)
      (pointTopology (recouplingChart N k).point) (fun A : N.Recoupling k => g • A) := by
  apply continuous_of_pullback _ _ _ (N.gaugePullback k g)
  intro A
  exact N.specialize_comp_gaugePullback k g A

end CatLib.FusionMultiplicity.Rules
