/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:15:26 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeStabilizer
public import CatLib.FusionCategory.Pointed.DoubleCosetGrading
public import CatLib.Models.GradedVec.Twist.SubgroupDecomposition

/-! # The stabilizer algebra of a double coset -/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra
open DoubleCosetSupport TwistedGradedVec MonoidalLeftAction
open scoped MonoidalLeftAction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {hω : IsAssociatorCocycle ω} {H : Subgroup G} {ψ : H → H → kˣ}
  {hψ : IsSubgroupAlgebraCochain ω H ψ}
local notation "T" => TwistedGradedVec ω hω
local notation "Alg" => algebra H (Set.toFinite _) ψ hψ hω
local notation "D" => GroupTheoreticalCategory hω H ψ hψ
local notation "L" => TwistedGradedVec.homogeneousLine ω hω
local notation "q" => DoubleCoset.mk H H

local notation "M" => RightModules (Mon.X (algebra H (Set.toFinite _) ψ hψ hω))
local notation "R" => RightModules.regular (Mon.X (algebra H (Set.toFinite _) ψ hψ hω))
local notation "W" => LeftActionModules (RightModules (Mon.X (algebra H (Set.toFinite _) ψ hψ hω)))
  (Mon.X (algebra H (Set.toFinite _) ψ hψ hω))

/-- The subgroup H ∩ xHx⁻¹, expressed as a subgroup of H. -/
def stabilizerAt (H : Subgroup G) (x : G) : Subgroup H where
  carrier := {a | x⁻¹ * a.val * x ∈ H}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change x⁻¹ * (a.val * b.val) * x ∈ H
    rw [show x⁻¹ * (a.val * b.val) * x = (x⁻¹*a.val*x)*(x⁻¹*b.val*x) by group]
    exact H.mul_mem ha hb
  inv_mem' {a} ha := by
    change x⁻¹ * a.val⁻¹ * x ∈ H
    rw [show x⁻¹ * a.val⁻¹ * x = (x⁻¹*a.val*x)⁻¹ by group]
    exact H.inv_mem ha

abbrev freeAt (x : G) : M := (rightModuleMonad (Alg).X).free.obj (L x)
local notation "V" => @freeAt k G _ _ _ ω hω H ψ hψ

theorem freeAt_simple (x : G) : Simple (V x) := by
  let : Simple R := simple_regular H (Set.toFinite _) ψ hω hψ
  exact simple_freeLine ω hω (Alg).X x

theorem stabilizerAt_iff (x : G) (a : H) :
    Nonempty (V x ≅ L a.val ⊙ₗ V x) ↔ a ∈ stabilizerAt H x := by
  let := simpleAction ω hω M
  let : Simple R := simple_regular H (Set.toFinite _) ψ hω hψ
  let i := SimpleClass.of R
  let e : (x • i).rep ≅ V x := simpleActionRep ω hω M x i ≪≫
    (actionLeft M (L x)).mapIso (SimpleClass.repOfIso R)
  let f : (a.val • x • i).rep ≅ L a.val ⊙ₗ V x :=
    simpleActionRep ω hω M a.val (x • i) ≪≫ (actionLeft M (L a.val)).mapIso e
  have eq : Nonempty (V x ≅ L a.val ⊙ₗ V x) ↔ a.val • x • i = x • i := by
    constructor
    · rintro ⟨t⟩
      simpa using SimpleClass.of_eq_iff.mpr ⟨f ≪≫ t.symm ≪≫ e.symm⟩
    · intro h
      exact ⟨e.symm ≪≫ eqToIso (congrArg SimpleClass.rep h.symm) ≪≫ f⟩
  have h : MulAction.stabilizer G i = H := stabilizer_regular hω H ψ hψ
  rw [eq]
  change _ ↔ x⁻¹ * a.val * x ∈ H
  exact (show a.val • x • i = x • i ↔ x⁻¹ * a.val * x ∈ MulAction.stabilizer G i by
    rw [MulAction.mem_stabilizer_iff,mul_smul,mul_smul,inv_smul_eq_iff]).trans
      (congrArg (fun S : Subgroup G => x⁻¹*a.val*x ∈ S) h).to_iff

abbrev inducedAt (x : G) : W := (leftActionMonad M (Alg).X).free.obj (V x)

variable [IsAlgClosed k]
local instance preservesSubgroupAction :
    PreservesFiniteColimits (actionLeft M (Alg).X) := (actionLeft_exact (Alg).X).2

theorem exists_projective_basis (x : G) :
    ∃ β : (stabilizerAt H x)ᵐᵒᵖ → (stabilizerAt H x)ᵐᵒᵖ → kˣ,
      Nonempty (ProjectiveEndBasis (inducedAt (hω := hω) (hψ := hψ) x) β) := by
  let := Fintype.ofFinite H
  let LL (a : H) : T := L a.val
  let j (a : H) : LL a ⟶ (Alg).X := basisInclusion H (Set.toFinite _) a
  let := freeAt_simple (hω := hω) (hψ := hψ) x
  let (a : H) : Simple (LL a ⊙ₗ V x) := by
    let := (isTensorInvertible_of_groupFamily (homogeneousLine ω hω)
      (TwistedGradedVec.lineUnitIso ω hω) (GradedVec.lineTensorIso k) a.val).isEquivalence_actionLeft M
    exact simple_obj (actionLeft M (L a.val)) (V x)
  let : (actionRight T (V x)).Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨p,hp,off,total⟩ := basis_presentation H hω ψ hψ
  exact LeftActionModules.exists_stabilizer_basis k (X := V x) LL j p hp off total
    (basis_mul H hω ψ hψ) (stabilizerAt H x) (stabilizerAt_iff x)

end CatLib.GroupTheoreticalCategory
