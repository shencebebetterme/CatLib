/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:39:02 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicOrbit.Swap

/-! # Reflections when the representation orbit has two points -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec SubgroupDatum
open scoped Classical TensorProduct
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {G k : Type} [Group G] [Field k]
local notation "V" => Untwisted k G
local notation "Z" => Center (Untwisted k G)
local notation "h₀" => trivialTwist k G
open FusionCenter DoubleTriple Limits BraidedAutEquivClass
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
variable [Fintype G] [IsAlgClosed k] [CharZero k]
local notation "S₀" => Subtype.val (canonicalCopy (𝕜 := k) G)
local notation "A" => BraidedAutEquivClass k (Center (Untwisted k G))
local notation "Sub" => ClosedSimpleClasses k (Center (Untwisted k G))
local notation "N" => trivial_normalized (𝕜 := k) G

open scoped IsMulCommutative
local notation "Stab" => MulAction.stabilizer (A) (S₀)
variable (R : Subgroup G) [R.Normal] [IsCyclic R]
local notation "L" => DoubleTriple.subcategory (trivialTwist k G) (diagonal kˣ R)

theorem moves_point (b : G) (ne : b ≠ 1) (hb : b ∈ R) :
    (show Sub from L) ≠ S₀ := by
  obtain ⟨Y,_,y,f⟩ := diagonal_test k R b hb
  intro e
  exact ne (canonical_flux (e ▸ y) b f)

theorem reflection (van : Subsingleton (ScalarH2 G kˣ))
    (b : G) (ne : b ≠ 1) (gen : Subgroup.zpowers b = R)
    (detect : ∀ p : MulAut G, IsConj b (p b) → ∃ x : G, p = MulAut.conj x)
    (two : (Stab).index = 2) (hit : ∃ u : A, u • S₀ = L)
    (a : A) (out : a ∉ Stab) : a^2 = 1 := by
  obtain ⟨u,e⟩ := hit
  have nu : u ∉ Stab := fun h => moves_point R b ne (gen ▸ Subgroup.mem_zpowers b)
    (e.symm.trans (MulAction.mem_stabilizer_iff.mp h))
  have h : a⁻¹*u ∈ Stab :=
    (Subgroup.mul_mem_iff_of_index_two two).mpr (iff_of_false
      (fun h => out ((Stab).inv_mem_iff.mp h)) nu)
  have f : u • S₀ = a • S₀ :=
    inv_smul_eq_iff.mp (by rw [← mul_smul]; exact MulAction.mem_stabilizer_iff.mp h)
  have s := f.symm.trans e
  refine swap_involution R van b gen detect a s ?_
  rw [← s,← mul_smul]
  exact MulAction.mem_stabilizer_iff.mp (Subgroup.mul_self_mem_of_index_two two a)

end CatLib.TwistedGradedVec