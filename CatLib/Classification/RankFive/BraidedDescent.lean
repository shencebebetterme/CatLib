/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:13:54 +08:00
-/
module

public import CatLib.Classification.RankFive.BraidedProfile
public import CatLib.Classification.RankFive.Complement
public import CatLib.Classification.RankFive.DescentMatrix
public import CatLib.FusionCategory.Sphericalization.BraidedSquares

/-! # From paired central transfers to the rank-five descent matrix -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter BalancedCover
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
attribute [local instance] FusionCategory.center Frobenius.coverBraiding
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "D" => Cover C
local notation "I" => SimpleClass C
open GrothendieckRing InducedUnit FusionCenter.Restriction CharacterProjector
open scoped ComplexConjugate
local notation "P" => coverPivotal C
local notation "F" => fusionGlobalFPDim (C := C) ℂ

open IntermediateField
open scoped IntermediateField
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "o" => (fusionUnitClass (C := C) ℂ)
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois

variable (nd : IsMugerNondegenerate C) [Fintype (SimpleClass (Cover C))]
    (γ : G) (maximum : ∀ σ : G, (σ (signedGlobal C)).re ≤ (γ (signedGlobal C)).re)
    [Subsingleton (Skeleton C)ˣ]

local notation "m" => braidedProfile nd γ maximum
variable (sep : SeparatedMasses C) (e : Fin 5 ≃ SimpleClass C) (e0 : e 0 = fusionUnitClass ℂ)


theorem separatedMasses_of_profile (h : (m).Separated) : SeparatedMasses C := by
  intro i j x q
  exact h i j x (congrArg (fun u : ℂ => (γ u).re) q)

include sep in
omit [Subsingleton (Skeleton C)ˣ] in
theorem conjugate_signed_square (i j : Fin 5) :
    ∑ t, γ (signedS nd (e i) (e t)) * γ (signedS nd (e t) (e j)) =
      if i = j then γ (signedGlobal C) else 0 := by
  simp_rw [← map_mul,← map_sum]
  rw [e.sum_comp (fun t => signedS nd (e i) t * signedS nd t (e j)),signedS_square nd sep]
  simp [apply_ite γ]


include e0 in
omit [Subsingleton (Skeleton C)ˣ] in
theorem conjugate_signed_entry (i j : Fin 5) :
    γ (signedS nd (e i) (e j)) / γ (signedS nd (e i) (e 0)) =
      γ (signedRow nd (e i) (e j)) := by
  rw [← map_div₀,e0,signedS_unit,signedS_row,mul_div_cancel_right₀ _ (simpleDimension_ne _)]

/-- Simultaneously renumber both characters by one equivalence. -/
def MassProfile.renumber {ι : Type*} [Fintype ι] (p : MassProfile ι)
    (r : Fin 5 ≃ ι) : G →* Equiv.Perm (Fin 5) :=
  r.symm.permCongrHom.toMonoidHom.comp p.π

theorem MassProfile.renumber_apply {ι : Type*} [Fintype ι] (p : MassProfile ι)
    (r : Fin 5 ≃ ι) (σ : G) (i : Fin 5) :
    r (p.renumber r σ i) = p.π σ (r i) :=
  r.apply_symm_apply _


/-- The conjugated signed S matrix, together with the unrotated positive weights. -/
def braidedDescent : DescentMatrix where
  K := dimensionField C
  S := Matrix.of (fun i j => γ (signedS nd (e i) (e j)))
  E := (γ (signedGlobal C)).re
  π := (m).renumber e
  q i := (m).q (e i)
  x i := (m).x (e i)
  pos := (signedGlobal_bounds γ).2.1
  unit := by simp [e0,signedS_unit,simpleDimension_unit]
  ne i := by
    simp only [Matrix.of_apply,e0,signedS_unit]
    exact (map_ne_zero γ).mpr (simpleDimension_ne _)
  real i j := Complex.conj_eq_iff_re.mp
    (dimensionField_conjugates_real C ⟨_,signedS_mem nd sep _ _⟩ γ)
  mem i j := aut_mem_of_normal _ (signedS_mem nd sep _ _) γ
  symm := Matrix.ext fun i j => congrArg γ (signedS_symm nd (e j) (e i))
  square := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,(signedGlobal_bounds γ).1]
    simpa [mul_ite] using conjugate_signed_square nd γ sep e i j
  integral i j := by
    rw [Matrix.of_apply,Matrix.of_apply,conjugate_signed_entry nd γ e e0,signedRow_action]
    exact signedRow_integral _ _ _

  action σ i j := by
    simp only [Matrix.of_apply,conjugate_signed_entry nd γ e e0]
    rw [MassProfile.renumber_apply]
    rw [aut_comm_of_abelian _ (signedRow_mem nd sep _ _) σ γ,signedRow_action]
    rfl
  weight i := by
    change (((γ (signedMass C (e i))).re : ℂ)) = _
    rw [signedMass_real,signedMass,map_div₀,map_pow,Matrix.of_apply,e0,signedS_unit,
      (signedGlobal_bounds γ).1]
  qpos i := (m).qpos _
  xpos i := (m).xpos _
  qsum := (e.sum_comp (m).q).trans (m).qsum
  xsum := (e.sum_comp (m).x).trans (m).xsum
  qaction σ i := by
    rw [MassProfile.renumber_apply]
    exact (m).qaction σ _
  xaction σ i := by
    rw [MassProfile.renumber_apply]
    exact (m).xaction σ _

  ratio i := (m).ratio _
  qmin σ := by
    rw [MassProfile.renumber_apply,e0]
    exact (m).qmin σ
  xmin i h := by
    rw [e0]
    exact perronMass_strict _ (fun g => h (e.injective (g.trans e0.symm)))
  amin σ := by
    rw [MassProfile.renumber_apply,e0]
    exact (m).amin _
  field_eq := by
    rw [e0]
    exact (m).field_eq

end CatLib.RankFive
