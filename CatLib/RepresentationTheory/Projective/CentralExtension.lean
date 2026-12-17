/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:58:41 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.Basic
public import Mathlib.Algebra.Central.End
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.RootsOfUnity.Basic

/-! # A finite central extension realizing a projective representation

Take all lifts of determinant one. The kernel is the group of scalar
matrices of determinant one, hence finite cyclic. This construction does
not require a choice of a cohomologous roots-of-unity-valued multiplier.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep

open Module
universe u v
variable {k : Type u} {G : Type v} [Field k] [Group G] {ψ : G → G → kˣ}
    (X : ProjectiveRep ψ)

/-- Pairs consisting of a group element and a determinant-one lift of its
projective action. Recording the group element keeps the construction valid
for nonfaithful projective representations. -/
def specialLinearExtension : Subgroup (G × (End k X.V)ˣ) where
  carrier := {z | LinearMap.det z.2.val = 1 ∧ ∃ c : kˣ, z.2.val = (c : k) • X.ρ z.1}
  one_mem' := ⟨map_one _, 1, by simp⟩
  mul_mem' := by
    rintro ⟨g, u⟩ ⟨h, v⟩ ⟨hu, a, ha⟩ ⟨hv, b, hb⟩
    change LinearMap.det (u.val * v.val) = 1 ∧
      ∃ c : kˣ, u.val * v.val = (c : k) • X.ρ (g * h)
    refine ⟨by rw [map_mul, hu, hv, one_mul], a * b * ψ g h, ?_⟩
    change u.val = (a : k) • X.ρ g at ha
    change v.val = (b : k) • X.ρ h at hb
    rw [ha, hb, smul_mul_assoc, mul_smul_comm, X.ρ_mul, smul_smul, smul_smul]
    simp
  inv_mem' := by
    rintro ⟨g, u⟩ ⟨hu, a, ha⟩
    change LinearMap.det (u⁻¹).val = 1 ∧ ∃ c : kˣ, (u⁻¹).val = (c : k) • X.ρ g⁻¹
    change LinearMap.det u.val = 1 at hu
    change u.val = (a : k) • X.ρ g at ha
    refine ⟨?_, (a * ψ g g⁻¹)⁻¹, ?_⟩
    · have h := congrArg LinearMap.det (Units.inv_mul u)
      simpa only [map_mul, hu, map_one, mul_one] using h
    · apply (show IsUnit u.val from u.isUnit).mul_right_inj.mp
      rw [Units.mul_inv, mul_smul_comm, ha, smul_mul_assoc, X.ρ_mul,
        mul_inv_cancel, X.ρ_one, smul_smul (a : k), Units.val_inv_eq_inv_val,
        Units.val_mul, inv_smul_smul₀ (mul_ne_zero a.ne_zero (ψ _ _).ne_zero)]

/-- The map down to the original group. -/
def extensionProjection : X.specialLinearExtension →* G :=
  (MonoidHom.fst _ _).comp X.specialLinearExtension.subtype

/-- The ordinary representation of the lift group. -/
def extensionRepresentation : Representation k X.specialLinearExtension X.V :=
  (Units.coeHom _).comp ((MonoidHom.snd _ _).comp X.specialLinearExtension.subtype)

theorem extensionRepresentation_det (z : X.specialLinearExtension) :
    LinearMap.det (X.extensionRepresentation z) = 1 := z.property.1

theorem extensionRepresentation_eq_smul (z : X.specialLinearExtension) :
    ∃ c : kˣ, X.extensionRepresentation z = (c : k) • X.ρ (X.extensionProjection z) :=
  z.property.2

theorem extension_ext {z w : X.specialLinearExtension}
    (hπ : X.extensionProjection z = X.extensionProjection w)
    (hρ : X.extensionRepresentation z = X.extensionRepresentation w) : z = w :=
  Subtype.ext (Prod.ext hπ (Units.ext hρ))



/-- Over an algebraically closed field each projective operator can be
rescaled to determinant one. -/
theorem extensionProjection_surjective [Nontrivial X.V] [IsAlgClosed k] :
    Function.Surjective X.extensionProjection := by
  intro g
  have hd : LinearMap.det (X.ρ g) ≠ 0 := ((LinearMap.isUnit_iff_isUnit_det _).mp
    ((End.isUnit_iff _).mpr (X.ρ_bijective g))).ne_zero
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (LinearMap.det (X.ρ g))⁻¹
    (finrank_pos (R := k) (M := X.V))
  have hd' : LinearMap.det (a • X.ρ g) = 1 := by
    rw [LinearMap.det_smul, ha, inv_mul_cancel₀ hd]
  have hu := (LinearMap.isUnit_iff_isUnit_det _).mpr (hd' ▸ isUnit_one)
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz, zero_pow (finrank_pos (R := k) (M := X.V)).ne'] at ha
    exact inv_ne_zero hd ha.symm
  exact ⟨⟨(g, hu.unit), hd', Units.mk0 a ha0, rfl⟩, rfl⟩

/-- The scalar lifts of the identity are precisely the roots of unity whose
order divides the dimension. -/
def scalarLift : rootsOfUnity (finrank k X.V) k →* X.extensionProjection.ker where
  toFun a := by
    let u := Units.map (algebraMap k (End k X.V)).toMonoidHom a.val
    have hu : u.val = (a.val : k) • (1 : End k X.V) := Algebra.algebraMap_eq_smul_one _
    exact ⟨⟨(1, u), by
      change LinearMap.det u.val = 1
      rw [hu, LinearMap.det_smul, map_one, mul_one]
      exact (mem_rootsOfUnity' _ _).mp a.property,
      a.val, by simpa using hu⟩, rfl⟩
  map_one' := Subtype.ext (Subtype.ext (Prod.ext rfl (map_one _)))
  map_mul' a b := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact (one_mul (1 : G)).symm
    · exact map_mul (Units.map (algebraMap k (End k X.V)).toMonoidHom) a.val b.val

theorem scalarLift_surjective : Function.Surjective X.scalarLift := by
  rintro ⟨z, hz⟩
  obtain ⟨a, ha⟩ := X.extensionRepresentation_eq_smul z
  change X.extensionProjection z = 1 at hz
  rw [hz, X.ρ_one] at ha
  have hx := X.extensionRepresentation_det z
  rw [ha, LinearMap.det_smul, map_one, mul_one] at hx
  refine ⟨⟨a, (mem_rootsOfUnity' _ _).mpr hx⟩, Subtype.ext (X.extension_ext ?_ ?_)⟩
  · exact hz.symm
  · change algebraMap k (End k X.V) (a : k) = X.extensionRepresentation z
    rw [Algebra.algebraMap_eq_smul_one, ha]

instance finite_extensionProjection_ker [Nontrivial X.V] : Finite X.extensionProjection.ker := by
  have : NeZero (finrank k X.V) := ⟨finrank_pos.ne'⟩
  exact Finite.of_surjective _ X.scalarLift_surjective

instance cyclic_extensionProjection_ker [Nontrivial X.V] : IsCyclic X.extensionProjection.ker := by
  have : NeZero (finrank k X.V) := ⟨finrank_pos.ne'⟩
  exact isCyclic_of_surjective _ X.scalarLift_surjective

instance finite_specialLinearExtension [Finite G] [Nontrivial X.V] : Finite X.specialLinearExtension :=
  X.extensionProjection.finite_iff_finite_ker_range.mpr ⟨inferInstance, inferInstance⟩

/-- The kernel of the determinant-one lift group is central. -/
theorem extensionProjection_ker_le_center :
    X.extensionProjection.ker ≤ Subgroup.center X.specialLinearExtension := by
  intro z hz
  change X.extensionProjection z = 1 at hz
  obtain ⟨a, ha⟩ := X.extensionRepresentation_eq_smul z
  rw [hz, X.ρ_one] at ha
  apply Subgroup.mem_center_iff.mpr
  intro w
  apply X.extension_ext
  · rw [map_mul, map_mul, hz, one_mul, mul_one]
  · rw [map_mul, map_mul, ha, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]

end CatLib.ProjectiveRep
