/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:21:15 +08:00
-/
module

public import CatLib.GroupTheory.IsocategoricalGroup
public import CatLib.Models.FiniteGroupRepresentations

/-! # Weights of a normal abelian subgroup -/

@[expose] public section
noncomputable section
namespace CatLib.Isocategorical
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {G : Type} [Group G]
open CategoryTheory MonoidalCategory
open scoped TensorProduct
namespace Datum
variable (D : Datum G)
local notation "W" => D.A →* ℂˣ
local notation "K" => G ⧸ D.A
variable {V U : FDRep ℂ G}
local notation "C" => FDRep ℂ G

def Weight (χ : W) (v : V) : Prop := ∀ a : D.A, V.ρ a.val v = (χ a : ℂ) • v

variable {D} {χ ψ : D.A →* ℂˣ} {v : V} {w : U}

theorem Weight.map (h : D.Weight χ v) (f : V ⟶ U) : D.Weight χ (V := U) (f.hom.hom.hom v) := by
  intro a
  have e : f.hom.hom.hom (V.ρ a.val v) = U.ρ a.val (f.hom.hom.hom v) :=
    congrArg (fun u => u.hom.hom v) (f.comm a.val)
  rw [← e, h, map_smul]

theorem Weight.tensor (h : D.Weight χ v) (e : D.Weight ψ w) :
    D.Weight (χ*ψ) (V := V ⊗ U) (v ⊗ₜ[ℂ] w) := by
  intro a
  change V.ρ a.val v ⊗ₜ[ℂ] U.ρ a.val w = _
  rw [h,e,TensorProduct.smul_tmul_smul, MonoidHom.mul_apply,Units.val_mul]

theorem Weight.translate (h : D.Weight χ v) (x : G) :
    D.Weight (D.act (D.q x) χ) (V := V) (V.ρ x v) := by
  intro a
  obtain ⟨a,rfl⟩ := (D.action (D.q x)).surjective a
  rw [← Module.End.mul_apply, ← map_mul, action_mul, map_mul, Module.End.mul_apply, h,
    map_smul, act_apply]

theorem Weight.unique (h : D.Weight χ v) (e : D.Weight ψ v) (n : v ≠ 0) : χ = ψ :=
  MonoidHom.ext fun a => Units.ext (smul_left_injective ℂ n ((h a).symm.trans (e a)))

variable (D) [Finite G]
attribute [local instance] Fintype.ofFinite

theorem sum_characters (a : D.A) :
    ∑ χ : W, (χ a : ℂ) = if a = 1 then (Nat.card D.A : ℂ) else 0 := by
  split
  · subst a
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  · rename_i ne
    obtain ⟨ρ,n⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity D.A ℂ ne
    have e : (ρ a : ℂ) * (∑ χ : W, (χ a : ℂ)) = ∑ χ : W, (χ a : ℂ) := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun χ => rfl
    by_contra m
    exact n (Units.ext (mul_right_cancel₀ m (e.trans (one_mul _).symm)))

def proj (V : C) (χ : W) : Module.End ℂ V :=
  (Nat.card D.A : ℂ)⁻¹ • ∑ a : D.A, (χ a : ℂ) • V.ρ a.val⁻¹

theorem proj_weight (χ : W) (v : V) : D.Weight χ (V := V) (D.proj V χ v) := by
  intro x
  simp only [proj, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  rw [smul_comm (χ x : ℂ)]
  congr 1
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight x⁻¹)
  intro a
  change _ = (χ x : ℂ) • (χ (a*x⁻¹) : ℂ) • V.ρ (a*x⁻¹).val⁻¹ v
  rw [← Module.End.mul_apply, ← map_mul, smul_smul, ← Units.val_mul, ← map_mul,
    mul_comm x, inv_mul_cancel_right, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv]

theorem sum_proj (v : V) : ∑ χ : W, D.proj V χ v = v := by
  simp only [proj, LinearMap.smul_apply, LinearMap.sum_apply, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_characters]
  rw [Finset.sum_eq_single 1]
  · simp [inv_smul_smul₀]
  · intro a _ ne
    simp [ne]
  · simp

variable {D}
theorem Weight.proj (h : D.Weight χ v) (ψ : W) :
    D.proj V ψ v = if χ = ψ then v else 0 := by
  have off (ρ : W) (ne : χ ≠ ρ) : D.proj V ρ v = 0 := by
    have w : D.Weight χ (V := V) (D.proj V ρ v) := by
      intro a
      simp only [Datum.proj, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
      have e (x : D.A) : V.ρ x.val⁻¹ v = (χ x⁻¹ : ℂ) • v := h x⁻¹
      simp only [Finset.smul_sum, e, map_smul, h a, smul_smul, mul_left_comm, mul_comm]
    exact by_contra fun n => ne (w.unique (D.proj_weight ρ v) n)
  split
  · subst ψ
    exact (Finset.sum_eq_single χ (f := fun ρ => D.proj V ρ v)
      (fun ρ _ ne => off ρ (Ne.symm ne)) (by simp)).symm.trans (D.sum_proj v)
  · exact off ψ ‹_›

theorem weight_ext {M : Type} [AddCommGroup M] [Module ℂ M] {a c : V →ₗ[ℂ] M}
    (D : Datum G) (h : ∀ (χ : D.A →* ℂˣ) (v : V), D.Weight χ v → a v = c v) : a = c := by
  ext v
  rw [← D.sum_proj v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun χ _ => h χ _ (D.proj_weight χ v)

end Datum
end CatLib.Isocategorical
