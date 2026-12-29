/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:15:32 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.PerronOrbitBound
public import CatLib.FusionCategory.Dimension.WeakIntegralityIndex

/-! # Simultaneous motion of the two dimension characters

Any automorphism moving the global Frobenius–Perron dimension moves both
the ordinary Perron row and the signed pivotal row. The second assertion
uses the Perron mass of the latter, not its formal codegree.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Sector
open CategoryTheory MonoidalCategory CharacterProjector IntrinsicSphericalization
open BalancedCover SphericalCharacter Codegree
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 820000

local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)

theorem orbit_ne_fixed {T : Type*} [Ring T] {x y : T →+* ℂ}
    (fixed : ∀ σ : G, σ.toRingHom.comp y = y) {τ : G} (moves : τ.toRingHom.comp x ≠ x)
    (σ : G) : σ.toRingHom.comp x ≠ y := by
  intro eq
  have e : x = y := by
    ext z
    apply σ.injective
    exact DFunLike.congr_fun (eq.trans (fixed σ).symm) z
  exact moves (e.symm ▸ fixed τ)

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "K" => (signedGrothendieckRing C →+* ℂ)
local notation "D" => Cover C
local notation "A" => centralClass (coverPivotal C) (coverPivotal_spherical C)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "F" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "e" => signedDimensionCharacter C
local notation "O" => rowOrbit (d)
local notation "M" => inductionMass C

omit [Fintype (SimpleClass C)] in
theorem moving (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    ∃ σ : G, σ (F) ≠ (F) := by
  by_contra! h
  obtain ⟨m,hm⟩ := integer_of_fixed_complex
    ((fusionGlobalFPDim_isIntegral (C := C) ℂ).map Complex.ofRealHom.toIntAlgHom) h
  exact irr ⟨m,by exact_mod_cast (show (F) = (m : ℂ) from hm.symm)⟩

theorem perron_ne {σ : G} (moves : σ (F) ≠ (F)) : σ.toRingHom.comp (d) ≠ (d) := by
  intro eq
  apply moves
  rw [← Frobenius.Tower.OrbitDegree.fp_codegree]
  exact ((dualCodegree_comp σ.toRingHom (d)).symm.trans (congrArg dualCodegree eq))

variable [Fintype (SimpleClass (Cover C))]

theorem signed_ne {σ : G} (moves : σ (F) ≠ (F)) : σ.toRingHom.comp (e) ≠ (e) := by
  intro eq
  have h := inductionMass_action C σ (e)
  rw [characterPerm_apply,eq,inductionMass_unit,Complex.ofReal_inv,map_inv₀] at h
  exact moves (inv_injective h)

theorem pair_sum (card : (O).card = 2) {σ : G} (moves : σ (F) ≠ (F)) :
    (∑ ψ ∈ O, (dualCodegree ψ)⁻¹) = (M (e) : ℂ) + (M (σ.toRingHom.comp (e)) : ℂ) := by
  have left := perron_ne moves
  have orbit : O = {d,σ.toRingHom.comp (d)} := by
    apply Finset.eq_of_subset_of_card_le _ _ |>.symm
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact self_mem_rowOrbit _
      · exact comp_mem_rowOrbit _ _
    rw [card,Finset.card_pair left.symm]
  have h : dualCodegree (σ.toRingHom.comp (d)) = σ (dualCodegree (d)) :=
    dualCodegree_comp σ.toRingHom (d)
  rw [orbit,Finset.sum_pair left.symm,h,← characterPerm_apply,← inductionMass_action,
    inductionMass_unit,Complex.ofReal_inv,map_inv₀,Frobenius.Tower.OrbitDegree.fp_codegree]

end CatLib.RankFive.Sector
