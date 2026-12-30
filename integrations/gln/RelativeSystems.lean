/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:25:53 +08:00
-/
import integrations.gln.DirectImages
import integrations.gln.PointCurves
import AnabelianGeometry.Foundations.EtaleCohomology.MeanValue.TraceBound

/-! # From complex representations at a place to row systems

Use the inverse transpose so that the right action on covectors by
the inverse Galois element agrees with our left coefficient action.
The Frobenius spectra below therefore use arithmetic Frobenius.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical
open HE LocalSystemEquidistribution FrobeniusDegreeDensity
open External.Companion
set_option synthInstance.maxHeartbeats 280000
namespace Relative
open Valuations SpecializationOpenStabilizer
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed
open GenericPurity
open Module Matrix
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 45000
variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
local notation "L₀" => FractionFieldClosure A
local notation "Ω" => FractionFieldClosure B
local notation "Γ₀" => FractionFieldGaloisGroup A
local notation "Γ" => FractionFieldGaloisGroup B
variable {V k : Type} [Field k] [Finite k] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
local notation "E₀" => PadicAlgCl ℓ
local notation "I₀" => Fin (finrank ℂ V)

variable {ρ : Representation ℂ (FractionFieldGaloisGroup B) V} (c : PlaceContinuous κ.toRingHom ρ)

abbrev rows : LadicGaloisSystem ℓ B where
  d := finrank ℂ V
  ρ := (show Γ →* Matrix I₀ I₀ E₀ from {
    toFun := fun g => (matrixPlace V κ (ρ g⁻¹)).transpose
    map_one' := by rw [inv_one,map_one,map_one,transpose_one]
    map_mul' := fun g h => by rw [_root_.mul_inv_rev,map_mul,map_mul,transpose_mul]
  }).toHomUnits
  cont i j := by
    change Continuous (fun g : Γ => matrixPlace V κ (ρ g⁻¹) j i)
    simp_rw [matrixPlace.coeff]
    exact (c _).comp continuous_inv
  fin := by
    obtain ⟨E,fin,h⟩ := compact_coefficients (κ := κ) c
    exact ⟨E,fin,fun g i j => h g⁻¹ j i⟩

theorem matrix (g : Γ) : M (rows c) g = (matrixPlace V κ (ρ g⁻¹)).transpose := rfl

theorem row_action (g : Γ) (v : V) :
    vectorPlace V κ v ᵥ* (M (rows c) g⁻¹) = vectorPlace V κ (ρ g v) := by
  rw [matrix,inv_inv,vecMul_transpose,vectorPlace_apply]

theorem row_trace (g : Γ) : (M (rows c) g⁻¹).trace = κ (character ρ g) := by
  rw [matrix,inv_inv,Matrix.trace_transpose,matrixPlace.trace]
  rfl

theorem row_roots (g : Γ) :
    rt (rows c) g⁻¹ = (ρ g).charpoly.roots.map κ := by
  rw [rt,matrix,inv_inv,Matrix.charpoly_transpose,matrixPlace.charpoly,
    (IsAlgClosed.splits _).roots_map]
  rfl

theorem row_one (g : Γ) : (rows c).ρ g = 1 ↔ ρ g = 1 := by
  rw [M_one,matrix,← transpose_one (n := I₀) (α := E₀),transpose_inj,
    ← map_one (matrixPlace V κ),(matrixPlace V κ).injective.eq_iff]
  change g⁻¹ ∈ ρ.ker ↔ g ∈ ρ.ker
  exact ρ.ker.inv_mem_iff

variable [Algebra k B] {b : B}

omit [Finite k] in
theorem row_unr : (rows c).Unr (AlgebraicClosure k) k b ↔ Unram k b ρ :=
  ⟨fun h g ⟨z,m,e⟩ => (row_one c g).mp (h z m g e),
    fun h z m g e => (row_one c g).mpr (h g ⟨z,m,e⟩)⟩

omit [Finite k] in
theorem row_pure (h : PureOver (points k b) ρ) :
    IsPureOfModulus k (AlgebraicClosure k) (rows c) b κ.symm.toRingHom 1 := by
  intro n hn z hz g hg x hx
  rw [row_roots] at hx
  obtain ⟨x,m,rfl⟩ := Multiset.mem_map.mp hx
  change ‖κ.symm (κ x)‖ = _
  rw [κ.symm_apply_apply,one_pow]
  exact h g n ⟨hn,z,hz,hg⟩ x m

variable [Algebra k A] [IsScalarTower k A B]

theorem Projection.extend (P : Projection A B) (g : Γ₀) :
    ∃ g' : Γ, ∀ x, g' (P.e x) = P.e (g x) := by
  obtain ⟨y,rfl⟩ := P.onto g
  exact ⟨y,fun x => (P.act y x).symm⟩

omit [Finite k] in
theorem Projection.restriction (P : Projection A B) :
    IsGaloisRestrictionAlong (AlgebraicClosure k) (IsScalarTower.toAlgHom k A B) P.q := by
  obtain ⟨r,h,u⟩ := exists_isGaloisRestrictionAlong (AlgebraicClosure k)
    (IsScalarTower.toAlgHom k A B) P.e P.base P.extend
  have e : r = P.q := MonoidHom.ext fun g => AlgEquiv.ext fun x =>
    P.e.injective ((u _ _).symm.trans (P.act _ _).symm)
  exact e ▸ h

omit [IsScalarTower k A B] in
theorem Projection.hyp [Algebra.FiniteType k A] (P : Projection A B)
    (hl : (ℓ : k) ≠ 0) (nb : Nice k B b) (tr : Algebra.trdeg A B = 1) (u : Unram k b ρ) :
    PushforwardHypotheses k (AlgebraicClosure k) b (rows c) P.e :=
  ⟨⟨inferInstance,inferInstance,hl⟩,inferInstance,nb,P.base,tr,P.extend,(row_unr c).mpr u⟩

end Relative
end CatLib.Frobenius.Gln
