/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:15:27 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.MixedBimodules
public import CatLib.FusionCategory.Pointed.GroupTheoretical

/-! # Gelaki's extension formula in finite group and cochain coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open GradedVec.SubgroupAlgebra RelativeSequence
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ}
    (hω : IsAssociatorCocycle ω) (H : Subgroup G) (ψ : H → H → kˣ)

/-- For the differential dψ(a,b,c) = ψ(b,c)ψ(a,bc)/(ψ(ab,c)ψ(a,b)),
the multiplication in Vec(G,ω) uses the inverse cochain. -/
theorem multiplication_cochain (d : ∀ a b c : H, associatorCoboundary ψ a b c = ω a b c) :
    IsSubgroupAlgebraCochain ω H (fun a b => (ψ a b)⁻¹) := by
  intro a b c
  rw [← d,associatorCoboundary]
  rw [← mul_inv_rev,mul_comm (ψ b c)⁻¹,← mul_inv_rev,div_eq_mul_inv,
    mul_right_comm,mul_inv_cancel,one_mul]

variable [Finite G] [IsAlgClosed k] [CharZero k] (hψ : IsSubgroupAlgebraCochain ω H ψ)
local notation "A" => algebra H (Set.toFinite _) ψ hψ hω
local notation "K" => GroupTheoreticalCategory hω H ψ hψ

/-- The actual bimodule tensor category gives the comparison on the right
module category by relative tensor product. -/
def subgroup_witness :
    MoritaDualEquivalence (C:=TwistedGradedVec ω hω) (D:=K) k (RightModules (A).X) := by
  let : Simple (RightModules.regular (A).X) := simple_regular H (Set.toFinite _) ψ hω hψ
  let : Nonempty (SimpleClass (RightModules (A).X)) := ⟨SimpleClass.of (RightModules.regular (A).X)⟩
  exact bimoduleMoritaDual k (A) (separable hω H ψ hψ) (semisimple_indecomposable hω H ψ hψ).2

variable (L : Subgroup G) (η : L → L → kˣ) (hη : IsSubgroupAlgebraCochain ω L η)
local notation "B" => algebra L (Set.toFinite _) η hη hω

/-- Gelaki (4) and Corollary 4.2. For every extension with the prescribed
mixed bimodule category, the dual has exact factors C(G,ω,L,η) and the
given quotient. The quotient need not itself be group-theoretical. -/
theorem subgroup_extension :
    MixedExtensions k (A) (B) (subgroup_witness hω H ψ hψ)
      (GroupTheoreticalCategory hω L η hη) :=
  mixed_extensions k (A) (B) (subgroup_witness hω H ψ hψ) (subgroup_witness hω L η hη)
    (RightModules.exactAction_of_separable k (A).X (separable hω H ψ hψ))
    (RightModules.exactAction_of_separable k (B).X (separable hω L η hη))

end CatLib.GroupTheoreticalCategory
