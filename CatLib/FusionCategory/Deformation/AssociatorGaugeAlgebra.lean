/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:39:33 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorBlocks
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import Mathlib.RingTheory.Smooth.Basic

/-! # The affine algebra of the normalized gauge group

The coordinate ring of `∏ᵥ GL(Vᵥ)` is the polynomial ring in the
matrix entries localized at the product of the determinants. In
particular it is an integral domain over every integral domain.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §7.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open Matrix MvPolynomial

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    (N : Rules I M) (R : Type) [CommRing R]

/-- A matrix coordinate in the factor indexed by vertex `t`. -/
abbrev GaugeCoordinate := Σ t : N.GaugeVertex, N.VertexSlots t × N.VertexSlots t

/-- One square matrix of independent variables for each allowed vertex. -/
def gaugeMatrix (t : N.GaugeVertex) :
    Matrix (N.VertexSlots t) (N.VertexSlots t) (MvPolynomial N.GaugeCoordinate R) :=
  Matrix.of fun i j => X ⟨t,i,j⟩

/-- The gauge group is the principal open set `D(∏ᵥ det Uᵥ)`. -/
def gaugeDeterminant : MvPolynomial N.GaugeCoordinate R :=
  ∏ t, (N.gaugeMatrix R t).det

/-- Coordinate ring of the normalized gauge group. -/
abbrev GaugeAlgebra := Localization.Away (N.gaugeDeterminant R)

/-- The normalized gauge group is finitely presented over every base. -/
theorem gaugeAlgebra_finitePresentation : Algebra.FinitePresentation R (N.GaugeAlgebra R) :=
  inferInstance

/-- Localizing the free polynomial algebra preserves formal smoothness. -/
theorem gaugeAlgebra_formallySmooth : Algebra.FormallySmooth R (N.GaugeAlgebra R) :=
  inferInstance

/-- The universal point of the normalized gauge group. -/
def universalGauge : N.VertexGauge (N.GaugeAlgebra R) := fun t =>
  GeneralLinearGroup.mk'' ((algebraMap _ (N.GaugeAlgebra R)).mapMatrix
    (N.gaugeMatrix R t)) (by
      rw [← RingHom.map_det]
      exact IsLocalization.Away.isUnit_of_dvd (N.gaugeDeterminant R)
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ t)))

@[simp] theorem universalGauge_apply (t : N.GaugeVertex) (i j : N.VertexSlots t) :
    (N.universalGauge R t).val i j =
      algebraMap _ (N.GaugeAlgebra R) (X (R := R) (σ := N.GaugeCoordinate) ⟨t,i,j⟩) := rfl

variable {N} {S : Type} [CommRing S]

/-- Apply a homomorphism of coefficient rings to each vertex matrix. -/
def mapGauge {R : Type} [CommRing R] (f : R →+* S) : N.VertexGauge R →* N.VertexGauge S where
  toFun u t := GeneralLinearGroup.map f (u t)
  map_one' := by ext t : 1; exact map_one (GeneralLinearGroup.map f)
  map_mul' g h := by ext t : 1; exact map_mul (GeneralLinearGroup.map f) (g t) (h t)

variable [Algebra R S] (u : N.VertexGauge S)

/-- Evaluation of the polynomial variables at a family of matrices. -/
def gaugeEval : MvPolynomial N.GaugeCoordinate R →ₐ[R] S :=
  aeval fun i => (u i.1).val i.2.1 i.2.2

omit [Fintype I] in
@[simp] theorem gaugeEval_matrix (t : N.GaugeVertex) :
    (gaugeEval R u).mapMatrix (N.gaugeMatrix R t) = (u t).val := by
  ext i j
  exact aeval_X (R := R) (fun i : N.GaugeCoordinate => (u i.1).val i.2.1 i.2.2) ⟨t,i,j⟩

theorem gaugeEval_det : IsUnit (gaugeEval R u (N.gaugeDeterminant R)) := by
  rw [gaugeDeterminant,map_prod]
  simp_rw [AlgHom.map_det,gaugeEval_matrix]
  refine ⟨∏ t, GeneralLinearGroup.det (u t),?_⟩
  simp

/-- Evaluation at an invertible family extends to the localization. -/
def gaugeSpecialize : N.GaugeAlgebra R →ₐ[R] S :=
  IsLocalization.Away.liftAlgHom (N.gaugeDeterminant R) (f := gaugeEval R u) (gaugeEval_det R u)

@[simp] theorem gaugeSpecialize_apply (t : N.GaugeVertex) (i j : N.VertexSlots t) :
    gaugeSpecialize R u ((N.universalGauge R t).val i j) = (u t).val i j := by
  rw [gaugeSpecialize,universalGauge_apply,IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq]
  exact aeval_X (R := R) (fun i : N.GaugeCoordinate => (u i.1).val i.2.1 i.2.2) ⟨t,i,j⟩

variable (N) (S)

/-- All algebra-valued points of the principal open are normalized gauges. -/
def gaugeAlgebraEquiv : (N.GaugeAlgebra R →ₐ[R] S) ≃ N.VertexGauge S where
  toFun f := mapGauge f.toRingHom (N.universalGauge R)
  invFun g := gaugeSpecialize R g
  left_inv f := by
    apply IsLocalization.algHom_ext (Submonoid.powers (N.gaugeDeterminant R))
    apply MvPolynomial.algHom_ext
    rintro ⟨t,i,j⟩
    exact gaugeSpecialize_apply R (mapGauge f.toRingHom (N.universalGauge R)) t i j
  right_inv g := by
    funext t
    exact Units.ext (Matrix.ext (gaugeSpecialize_apply R g t))

/-- Evaluation at the identity matrix in each factor. -/
def gaugeIdentity : N.GaugeAlgebra R →ₐ[R] R := gaugeSpecialize R (1 : N.VertexGauge R)

/-- Evaluate at the identity to see that the product of determinants
is nonzero, even in positive characteristic. -/
theorem gaugeDeterminant_ne_zero [Nontrivial R] : N.gaugeDeterminant R ≠ 0 := by
  intro h
  have hu := gaugeEval_det R (1 : N.VertexGauge R)
  rw [h,map_zero] at hu
  exact hu.ne_zero rfl

/-- The coordinate algebra of gauges is a domain whenever the base is. -/
theorem gaugeAlgebra_isDomain [IsDomain R] : IsDomain (N.GaugeAlgebra R) :=
  Localization.Away.isDomain (N.gaugeDeterminant_ne_zero R)

end CatLib.FusionMultiplicity.Rules
