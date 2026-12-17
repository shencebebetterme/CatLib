/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 21:47:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReflectionPair
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Periodic projective involutions in rank at most three -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate
open Module External
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem factor (A : End ℂ V) (d : finrank ℂ (LinearMap.range A) ≤ 1) :
    ∃ (v : V) (φ : Dual ℂ V), A = φ.smulRight v := by
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp d
  have cover (w : V) : ∃ c : ℂ, c • v.val = A w := by
    obtain ⟨c,hc⟩ := hv ⟨A w,w,rfl⟩
    exact ⟨c,congrArg Subtype.val hc⟩
  by_cases zero : v.val = 0
  · refine ⟨0,0,?_⟩
    ext w
    obtain ⟨c,hc⟩ := cover w
    rw [← hc,zero,smul_zero,LinearMap.smulRight_apply,smul_zero]
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one ℂ zero
  refine ⟨v.val,f.comp A,?_⟩
  ext w
  obtain ⟨c,hc⟩ := cover w
  rw [LinearMap.smulRight_apply,LinearMap.comp_apply,← hc,map_smul,hf,smul_eq_mul,mul_one]

theorem of_square (A : End ℂ V) (d : finrank ℂ V ≤ 3)
    {z : ℂ} (sq : A^2 = z • 1) {m : ℕ} (hm : 0 < m) (per : z^m = 1) :
    ScalarPlusRankOne A := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
  have step (b : ℂ) (hb : b^2 = z) (small : finrank ℂ (LinearMap.range (A - b • 1)) ≤ 1) :
      ScalarPlusRankOne A := by
    obtain ⟨u,φ,eq⟩ := factor _ small
    refine ⟨b,2*m,u,φ,by omega,by rw [pow_mul,hb,per],?_⟩
    rw [← eq,add_sub_cancel]
  by_cases le : finrank ℂ (LinearMap.range (A - a • 1)) ≤ 1
  · exact step a ha le
  apply step (-a) (by rw [neg_sq,ha])
  have sub : LinearMap.range (A - (-a) • 1) ≤ LinearMap.ker (A - a • 1) := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,← End.mul_apply,neg_smul,sub_neg_eq_add,
      mul_add,sub_mul,sub_mul,← pow_two,sq,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,
      smul_mul_assoc,one_mul,smul_smul,← pow_two,ha]
    simp
  have := Submodule.finrank_mono sub
  have := LinearMap.finrank_range_add_finrank_ker (A - a • 1)
  omega

theorem of_central_square [Nontrivial V] (ρ : Representation ℂ G V) (irr : ρ.IsIrreducible)
    (d : finrank ℂ V ≤ 3) {g : G} (central : ∀ h, Commute (g^2) h)
    (per : Periodic ρ (g^2)) : ScalarPlusRankOne (ρ g) := by
  let T : Representation.IntertwiningMap ρ ρ :=
    ⟨ρ (g^2),fun h => ((central h).map ρ).eq⟩
  obtain ⟨z,hz⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).surjective T
  have eq : ρ (g^2) = z • 1 := (congrArg Representation.IntertwiningMap.toLinearMap hz).symm
  obtain ⟨m,hm,pm⟩ := per
  apply of_square _ d ((map_pow ρ g 2).symm.trans eq) hm
  rw [map_pow,eq,smul_pow,one_pow] at pm
  exact smul_left_injective ℂ (one_ne_zero : (1 : End ℂ V) ≠ 0) (pm.trans (one_smul _ _).symm)

end CatLib.Frobenius.RankOneUpdate
