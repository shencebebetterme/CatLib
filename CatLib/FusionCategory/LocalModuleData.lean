/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:24:13 +08:00
-/
module

public import CatLib.FusionCategory.LocalModuleGauss
public import CatLib.Modular.NormalizedActionOver
public import CatLib.Modular.MugerNondegeneracy

/-! # Modular data of local modules

Kirillov–Ostrik, Theorem 4.5. The same twist normalization works on
both sides of condensation. The S normalization changes by the ribbon
dimension of the algebra. The statement accepts every normalization
satisfying the two presentation relations in the ambient category.
-/

public section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory FusionCenter TensorCategory
open scoped Matrix
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)
    (r : RibbonStructure C) (ht : r.θ.hom.app A = 𝟙 A) (hm : r.IsModular k)

local notation "a" => pivotalDimension k r.toPivotal A
local notation "l" => ribbon k A h r ht
local notation "B" => branchMatrixOver k A
include hm

/-- The local ribbon is modular and its dimension and signed Gauss sums
are obtained by dividing by the square and the first power of the index. -/
theorem modularData :
    letI := braidedFusion k A h
    (l).IsModular k ∧ premodularDim k (l).θ = premodularDim k r.θ / (a) ^ 2 ∧
    ∀ ε : ℤˣ, gaussSum k (l).θ ε = gaussSum k r.θ ε / (a) := by
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k (LocalModules A)
  have nd := r.isMugerNondegenerate_of_isModular k hm
  have hl := (l).isModular_of_isMugerNondegenerate k (nondegenerate k A h nd)
  refine ⟨hl, premodularDim_of_sMatrix_restriction k A h r ht hm hl
    (sMatrix_restriction_over k r A h ht), fun ε => ?_⟩
  rw [eq_div_iff (h.pivotalDimension_ne_zero r ht), mul_comm]
  exact (gaussSum_restriction_over k A h r ht hm ε).symm

/-- Both normalized generators intertwine restriction and projected
induction. Every pair of roots giving an ambient action yields a local action. -/
theorem normalized_modular_action
    [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    [Fintype (SimpleClass (LocalModules A))] [DecidableEq (SimpleClass (LocalModules A))]
    (D ζ : k) :
    letI := braidedFusion k A h
    let s := D⁻¹ • dualSMatrix k r.θ
    let t := ζ⁻¹ • twistMatrix k r.θ
    let s' := (D / (a))⁻¹ • dualSMatrix k (l).θ
    let t' := ζ⁻¹ • twistMatrix k (l).θ
    (s * t) ^ 3 = s ^ 2 → s ^ 4 = 1 →
      ((s' * t') ^ 3 = s' ^ 2 ∧ s' ^ 4 = 1) ∧
      s * B = B * s' ∧ t * B = B * t' ∧ (B)ᵀ * s = s' * (B)ᵀ ∧ (B)ᵀ * t = t' * (B)ᵀ := by
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  obtain ⟨hl, hd, hg⟩ := modularData k A h r ht hm
  intro s t s' t' h₃ h₄
  exact ⟨hm.normalized_relations_of_rescaling k hl (h.pivotalDimension_ne_zero r ht) hd
    (hg 1) D ζ h₃ h₄, normalized_branching_over k A h r ht hm hl
      (sMatrix_restriction_over k r A h ht) D ζ⟩

end CatLib.LocalModules
