/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:00:05 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Interpolation

/-! # Lifting scalar grouplikes to the left center -/

@[expose] public section
noncomputable section
namespace CatLib.HopfImage
open CategoryTheory MonoidalCategory Coalgebra FiniteModuleRep
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] [IsAlgClosed k]
    [Fintype (SimpleClass (FiniteModuleRep k H))]
local notation "C" => FiniteModuleRep k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance scalarLiftFusion : FusionCategory k (C) := semisimpleFusion k H
variable (X : FiniteModuleRep k H)
local notation "S" => generated k X
local notation "Q" => quotient k (S)
local notation "E" => image k (S)
local notation "P" => tensorPowerObject X
local notation "Γ" => scalars k X
local notation "J" => groupLikeSubgroupMap k (E) (Γ)


local notation "e" => leftKernel.projector (S)

/-- Extend by zero on the simple blocks outside the generated subcategory. -/
theorem lift_trivial {b : H} (u : IsGroupLikeElem k ((Q) b))
    {Y : C} (hy : (S).property Y) (t : Y.ρ b = 1) : b * (e) ∈ leftKernel Y := by
  intro Z z y
  rw [map_mul,Module.End.mul_apply,leftKernel.projector_mem _ hy,map_mul,Module.End.mul_apply]
  have w : (tensor Z Y).ρ b ∘ₗ (TensorProduct.mk k Z.V Y.V).flip y ∘ₗ Z.ρ (e) =
      (TensorProduct.mk k Z.V Y.V).flip y ∘ₗ Z.ρ b ∘ₗ Z.ρ (e) := by
    apply linear_ext k (Y := Z)
    intro i f hf v
    change (tensor Z Y).ρ b (Z.ρ (e) (f.hom.hom v) ⊗ₜ[k] y) =
      Z.ρ b (Z.ρ (e) (f.hom.hom v)) ⊗ₜ[k] y
    rw [← f.comm,leftKernel.projector_apply,simpleSupportProjector_rep]
    split
    next hi =>
      have eq := (tensorMap f (𝟙 Y)).comm b (v ⊗ₜ[k] y)
      rw [tensor_of_groupLike k X u (((S).simple_rep i).mpr hi) hy,t] at eq
      rw [← f.comm]
      exact eq.symm
    next =>
      change (tensor Z Y).ρ b (f.hom.hom 0 ⊗ₜ[k] y) = Z.ρ b (f.hom.hom 0) ⊗ₜ[k] y
      rw [map_zero,TensorProduct.zero_tmul,map_zero,map_zero,TensorProduct.zero_tmul]
  exact DFunLike.congr_fun w z

theorem trivial_end {b : H} (u : IsGroupLikeElem k ((Q) b))
    {z : k} (s : X.ρ b = z • 1) : (tensor X (dual X)).ρ b = 1 := by
  have h : (S).property (dual X) := (S).rightDual_mem (mem k X)
  have d (φ : Module.Dual k X.V) : z • (dual X).ρ b φ = φ := by
    apply LinearMap.ext
    intro v
    have eq := dualEvaluation_comm X b (φ ⊗ₜ[k] v)
    rw [tensor_of_groupLike k X u h (mem k X),s,unit_ρ_apply,
      (counit_restrict k (S) b).symm.trans u.counit_eq_one,one_mul] at eq
    change (show Module.Dual k X.V from (dual X).ρ b φ) (z • v) = φ v at eq
    rw [map_smul] at eq
    exact eq
  apply TensorProduct.ext'
  intro x φ
  erw [tensor_of_groupLike k X u (mem k X) h,s]
  change (z • x) ⊗ₜ[k] (dual X).ρ b φ = x ⊗ₜ[k] φ
  rw [TensorProduct.smul_tmul,d]

def centerImage : Subalgebra k (E) := (leftCenter X).map (Q).toAlgHom

theorem lift_scalar (g : Γ) : g.val.val ∈ centerImage k X := by
  obtain ⟨b,hb⟩ := quotient_surjective k (S) g.val.val
  have u : IsGroupLikeElem k ((Q) b) := hb.symm ▸ g.val.isGroupLikeElem_val
  obtain ⟨z,s⟩ := g.property
  have t : X.ρ b = (z : k) • 1 := by rw [← action_quotient k X,hb];exact s
  have h : (S).property (tensor X (dual X)) :=
    (S).isTensor.tensor (mem k X) ((S).rightDual_mem (mem k X))
  refine ⟨b * (e),lift_trivial k X u h (trivial_end k X u t),?_⟩
  change (Q) (b * (e)) = _
  rw [map_mul,hb,quotient_scalar k X (leftKernel.projector_mem _ (mem k X)),
    leftKernel.counit_projector,map_one,mul_one]

theorem scalar_le (x : MonoidAlgebra k (Γ)) : (J) x ∈ centerImage k X := by
  let := finite_groupLike k (E)
  let := Fintype.ofFinite (Γ)
  let b := MonoidAlgebra.basis (Γ) k
  rw [← b.sum_repr x,map_sum]
  apply Subalgebra.sum_mem
  intro g _
  rw [map_smul]
  apply Subalgebra.smul_mem
  rw [scalar_basis]
  exact lift_scalar k X g

theorem centerImage_eq [Nontrivial X.V] [CharZero k]
    (comm : ∀ i j : SimpleClass (C), fusionClassBasis k i * fusionClassBasis k j =
      fusionClassBasis k j * fusionClassBasis k i) :
    centerImage k X = (J).toAlgHom.range := by
  apply le_antisymm
  · rintro _ ⟨a,h,rfl⟩
    exact scalar_image k X (leftCenter.scalar_power X comm h)
  · rintro _ ⟨a,rfl⟩
    exact scalar_le k X a

end CatLib.HopfImage
