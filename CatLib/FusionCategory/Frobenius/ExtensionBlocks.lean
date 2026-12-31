/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:12:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InvariantExtensions

/-! # The extension class of an upper triangular representation

A vector space complement gives coordinates on the quotient. A
primitive on any set of group elements corrects the complement
to intertwine every element of that set.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Weights
open Module LinearMap
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open adicCocycles groupCohomology Companion.Diagonal

variable {A V L : Type} [Group A] [TopologicalSpace A] [AddCommGroup V] [Module ℂ V]
  [NormedField L] {κ : ℂ →+* L} {P Q : Submodule ℂ V}
  (d : IsCompl P Q) (ρ : Representation ℂ A V) (h : ∀ g, ∀ v ∈ P, ρ g v ∈ P)
local notation "α" => inside d ρ h
local notation "β" => outside d ρ h


omit [TopologicalSpace A] in
theorem inc (g : A) (u : P) : (α g u).val = ρ g u :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left d (h g u u.property))

omit [TopologicalSpace A] in
theorem proj (g : A) (v : V) :
    Q.projectionOnto P d.symm (ρ g v) = β g (Q.projectionOnto P d.symm v) := by
  conv_lhs =>
    rw [← Submodule.projection_add_projection_eq_self d v,map_add,map_add,
      Submodule.projection_apply,
      Submodule.projectionOnto_apply_of_mem_right d.symm
        (h g _ (P.projectionOnto Q d v).property),zero_add]
  rfl

/-- The upper right block, normalized on the right. -/
def off (g : A) : Q →ₗ[ℂ] P :=
  (P.projectionOnto Q d) ∘ₗ (ρ g ∘ₗ (Q.subtype ∘ₗ β g⁻¹))

omit [TopologicalSpace A] in
theorem off_right (g : A) (v : Q) : off d ρ h g (β g v) = P.projectionOnto Q d (ρ g v) := by
  change P.projectionOnto Q d (ρ g (β g⁻¹ (β g v))) = _
  rw [Representation.inv_self_apply]

omit [TopologicalSpace A] in
theorem split_value (g : A) (v : Q) :
    ρ g v = (off d ρ h g (β g v)).val + (β g v).val := by
  rw [off_right]
  exact (Submodule.projection_add_projection_eq_self d (ρ g v)).symm

omit [TopologicalSpace A] in
theorem off_mul (g j : A) :
    off d ρ h (g*j) = Representation.linHom β α g (off d ρ h j) + off d ρ h g := by
  apply LinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := show ∃ u, β (g*j) u = v from
    ⟨_,Representation.self_inv_apply _ _ v⟩
  rw [off_right,map_mul,map_mul,End.mul_apply,End.mul_apply,LinearMap.add_apply,off_right]
  change P.projectionOnto Q d (ρ g (ρ j u)) =
    α g (off d ρ h j (β g⁻¹ (β g (β j u)))) + _
  rw [Representation.inv_self_apply,split_value d ρ h j u,map_add,map_add,← inc d ρ h,
    Submodule.projectionOnto_apply_left]

variable [FiniteDimensional ℂ V] [ContinuousInv A] (c : PlaceContinuous κ ρ)

include c in
theorem off_continuous : PlaceContinuous κ (off d ρ h) := by
  apply PlaceContinuous.operator
  intro v
  have b : PlaceContinuous κ β := c.map (projectEnd d.symm)
  exact (c.apply (((b.comp continuous_inv).map (LinearMap.applyₗ v)).map Q.subtype)).map
    (P.projectionOnto Q d)

def extension (c : PlaceContinuous κ ρ) : adicCocycles κ (Representation.linHom β α) :=
  ⟨⟨off d ρ h,(mem_cocycles₁_iff _).mpr (off_mul d ρ h)⟩,off_continuous d ρ h c⟩

def corrected {P Q : Submodule ℂ V} (u : Q →ₗ[ℂ] P) : Q →ₗ[ℂ] V :=
  Q.subtype - (P.subtype ∘ₗ u)

omit [TopologicalSpace A] [ContinuousInv A] [FiniteDimensional ℂ V] in
theorem corrected_commute (u : Q →ₗ[ℂ] P) {g : A}
    (k : Representation.linHom β α g u - u = off d ρ h g) (v : Q) :
    corrected u (β g v) = ρ g (corrected u v) := by
  have w : α g (u (β g⁻¹ (β g v))) - u (β g v) = off d ρ h g (β g v) :=
    LinearMap.congr_fun k _
  rw [Representation.inv_self_apply] at w
  change (β g v).val - (u (β g v)).val = ρ g (v.val - (u v).val)
  rw [map_sub,split_value d ρ h g v,← w,Submodule.coe_sub,inc]
  abel

end CatLib.Frobenius.External.Companion.Weights
