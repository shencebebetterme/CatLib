/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:08:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.ConjugatedEntries

/-! # A trace function on projective transports

On matrix units the conjugation action recovers the product of the
trace with the inverse operator. Taking its determinant makes the
density argument independent of all choices of scalar lift.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open Module IsLocalRing Filter Topology
variable {G R K D : Type} [TopologicalSpace G] [CommRing R] [IsLocalRing R]
    [Field K] [Algebra R K] [Fintype D] [DecidableEq D]
    {f g : G → K}
variable [Group G] {L : MRep G D R} {ι : R →+* K}
    {V : Type} [AddCommGroup V] [Module K V] {ρ : Representation K G V}
variable {X : Type} [TopologicalSpace X] {a : X → G → G}
variable [FiniteDimensional K V] [IsAlgClosed K]

/-- This quotient is unchanged by scaling a transport operator. -/
def projectiveTrace (T : (End K V)ˣ) : K :=
  (LinearMap.trace K V T.val) ^ finrank K V * LinearMap.det (T⁻¹).val

theorem Coefficients.projective_trace (t : Adic L)
    (c : Coefficients (scalar (algebraMap R K) L) ρ) (s : ρ.IsIrreducible)
    (h : ∀ g, Continuous (fun x => a x g)) :
    ∃ f : X → K, Bounded R f ∧ ∀ x T, ActsAt a ρ x T → f x = projectiveTrace T := by
  let b := finBasis K V
  let I := Fin (finrank K V)
  let e := LinearMap.toMatrixAlgEquiv b
  let q (i k : I) : End K V →ₗ[K] K := {
    toFun M := e M i k
    map_add' x y := by simp
    map_smul' x y := by simp }
  choose v w r using fun (i j k : I) =>
    c.conjugated t s h (e.symm (Matrix.single i j 1)) (q i k)
  let B (x : X) : Matrix I I K := Matrix.of fun j k => ∑ i : I, v i j k x
  refine ⟨fun x => (B x).det,Bounded.matrix_det (A := B) (fun j k =>
    Bounded.sum Finset.univ (fun i => w i j k)),fun x T u => ?_⟩
  have z : B x = (e T.val).trace • e (T⁻¹).val := by
    ext j k
    change ∑ i, v i j k x = _
    rw [← conjugation_entry]
    apply Finset.sum_congr rfl
    intro i _
    rw [r i j k x T u]
    change e (_ * _ * _) i k = _
    rw [map_mul,map_mul,e.apply_symm_apply]
  change (B x).det = _
  rw [z,Matrix.det_smul,Fintype.card_fin,projectiveTrace,LinearMap.trace_eq_matrix_trace K b,
    ← LinearMap.det_toMatrix b]
  rfl

variable {ℓ : ℕ} [Fact ℓ.Prime] [Algebra (ZMod ℓ) K]

omit [IsAlgClosed K] [FiniteDimensional K V] in
theorem projectiveTrace_iff {T : (End K V)ˣ} (n : 0 < finrank K V)
    (u : IsIntegral (ZMod ℓ) (LinearMap.det T.val)) :
    IsIntegral (ZMod ℓ) (projectiveTrace T) ↔
      IsIntegral (ZMod ℓ) (LinearMap.trace K V T.val) := by
  have e : LinearMap.det (T⁻¹).val = (LinearMap.det T.val)⁻¹ := by
    apply mul_right_cancel₀ (T.isUnit.map LinearMap.det).ne_zero
    rw [inv_mul_cancel₀ (T.isUnit.map LinearMap.det).ne_zero,← map_mul,Units.inv_mul,map_one]
  rw [projectiveTrace,e]
  constructor
  · intro t
    apply IsIntegral.of_pow n
    simpa only [mul_assoc,inv_mul_cancel₀ (T.isUnit.map LinearMap.det).ne_zero,mul_one]
      using t.mul u
  exact fun t => (t.pow _).mul u.inv

variable [IsNoetherianRing R] [Finite (ResidueField R)]

omit [Algebra R K] in
theorem Coefficients.dense_trace (t : Adic L)
    (c : Coefficients (scalar ι L) ρ) (s : ρ.IsIrreducible)
    (h : ∀ g, Continuous (fun x => a x g))
    (d : Dense {x | ∃ T, ActsAt a ρ x T ∧ IsIntegral (ZMod ℓ) (projectiveTrace T)})
    {x : X} {U : (End K V)ˣ} (v : ActsAt a ρ x U) : IsIntegral (ZMod ℓ) (projectiveTrace U) := by
  let := ι.toAlgebra
  obtain ⟨f,b,e⟩ := c.projective_trace t s h
  have l : Dense {x | IsIntegral (ZMod ℓ) (f x)} := by
    apply d.mono
    rintro y ⟨T,q,z⟩
    change IsIntegral (ZMod ℓ) (f y)
    rwa [e y T q]
  rw [← e x U v]
  exact (b.closed_constants (ℓ := ℓ)).closure_subset (l x)

end CatLib.Frobenius.Deformation
