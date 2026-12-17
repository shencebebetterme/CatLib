/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:59:28 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.CyclicLocal

/-! # The four local lines exhaust the condensed category -/

@[expose] public section
noncomputable section
namespace CatLib.CyclicMetric
open CategoryTheory MonoidalCategory AbelianThreeCocycle FusionCenter Limits ModularHeight
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200
set_option maxHeartbeats 1800000

variable (N : ℕ) [NeZero N]
local notation "v" => cocycle N
local notation "Rg" => Mon.X (regular N)
local notation "D" => LocalModules Rg
attribute [local instance] braidedFusion commutative Abelian.hasFiniteBiproducts localFusion

theorem dimension_regular : fusionFPDim ℂ Rg = N := by
  let := Fintype.ofEquiv (G N) (RibbonModel.labels (v))
  rw [fusionFPDim_sum_simples, ← Equiv.sum_comp (RibbonModel.labels (v))]
  calc
    _ = ∑ g : G N, if g ∈ L N then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro g _
      let i := RibbonModel.labels (v) g
      let e : i.rep ≅ RibbonModel.line (v) g := SimpleClass.repOfIso _
      rw [(Linear.homCongr ℂ e (Iso.refl Rg)).finrank_eq, multiplicity,
        fusionFPDim_rep_of_invertible ℂ i (pointed N _ inferInstance)]
      split <;> simp
    _ = ↑(Nat.card (L N)) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ L N)]
      simp [Nat.card_eq_fintype_card]
    _ = N := by rw [card_L]

theorem dimension_ambient : fusionGlobalFPDim (C := Ambient N) ℂ = 4 * (N : ℝ)^2 := by
  let := Fintype.ofEquiv (G N) (RibbonModel.labels (v))
  rw [(pointed_iff_globalFPDim_eq_rank ℂ).mp (pointed N),
    ← Fintype.card_congr (RibbonModel.labels (v))]
  rw [← Fintype.card_congr (Multiplicative.ofAdd : ZMod (modulus N) ≃ G N), ZMod.card]
  simp [modulus]

theorem dimension_local :
    letI := (localFusion N).rigid
    fusionGlobalFPDim (C := D) ℂ = 4 := by
  let := (localFusion N).rigid
  rw [LocalModules.globalFPDim ℂ Rg (connected N) (nondegenerate N),
    dimension_regular, dimension_ambient, mul_div_cancel_right₀]
  have := NeZero.pos N
  positivity

/-- The quotient has no further simple objects, since its global dimension is four. -/
def numbering : Fin 4 ≃ SimpleClass D := by
  let := (localFusion N).rigid
  let := FiniteAbelianCategory.finite_simples (C := D) (k := ℂ)
  let := Fintype.ofFinite (SimpleClass D)
  refine Equiv.ofBijective (branchClass N)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨injective_branch N, ?_⟩)
  refine Nat.le_antisymm (Fintype.card_le_of_injective _ (injective_branch N)) ?_
  have h := rank_le_globalFPDim (C := D) ℂ
  rw [dimension_local] at h
  rw [Fintype.card_fin]
  exact_mod_cast h

theorem pointed_local : IsPointedTensorCategory (C := D) := by
  let := (localFusion N).rigid
  let := Fintype.ofEquiv (Fin 4) (numbering N)
  rw [pointed_iff_globalFPDim_eq_rank ℂ, dimension_local, ← Fintype.card_congr (numbering N)]
  simp

def underlyingIso (i : Fin 4) : (numbering N i).rep.obj.A ≅ (branch N i.val).obj.A :=
  (LocalModules.forget Rg).mapIso (branchIso N i)

theorem matrix (i j : Fin 4) :
    Module.finrank ℂ ((numbering N i).rep.obj.A ⟶ (numbering N j).rep.obj.A) =
      if i = j then N else 0 :=
  (Linear.homCongr ℂ (underlyingIso N i) (underlyingIso N j)).finrank_eq.trans (gram N i j)

def zeroIso : (numbering N 0).rep.obj.A ≅ Rg :=
  underlyingIso N 0 ≪≫ (LocalModules.forget Rg).mapIso
    (toSkeleton_eq_toSkeleton_iff.mp
      (show toSkeleton (branch N 0) = toSkeleton (𝟙_ D) from
        (branch_unit N 0).mpr (dvd_zero _))).some

theorem support (i : Fin 4) (a : G N) :
    Module.finrank ℂ ((fromSkeleton (Ambient N)).obj (degrees N a).val ⟶
        (numbering N i).rep.obj.A) =
      if a / label N i.val ∈ L N then 1 else 0 :=
  (Linear.homCongr ℂ (degreeIso N a) (underlyingIso N i)).finrank_eq.trans
    (branch_multiplicity N i.val a)

theorem class_eq (i : Fin 4) : (generator N ^ i.val).val = toSkeleton (numbering N i).rep :=
  (generator_pow N i.val).trans
    (toSkeleton_eq_toSkeleton_iff.mpr ⟨(branchIso N i).symm⟩)

end CatLib.CyclicMetric
