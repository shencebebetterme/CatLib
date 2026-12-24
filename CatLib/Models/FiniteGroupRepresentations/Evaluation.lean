/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:39:01 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.RegularCharacter
public import CatLib.FusionCategory.Dimension.MultifusionCodegree
public import CatLib.FusionRing.CharacterOrthogonality

/-! # Ring characters of the representation ring of a finite group

Evaluation at a group element is a ring character. Orthogonality of
irreducible characters of the group and of the based ring shows that
every complex ring character is obtained by evaluation.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory FusionCenter GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 125000

variable {G : Type} [Group G] [Fintype G] [Fintype (SimpleClass (FDRep ℂ G))]
local notation "R" => FDRep ℂ G
local notation "I" => SimpleClass (FDRep ℂ G)
local notation "K" => GrothendieckRing (FDRep ℂ G)

open Limits
attribute [local instance] Abelian.hasFiniteBiproducts

theorem character_sum_simples (X : R) (g : G) :
    X.character g = ∑ i : I, (Module.finrank ℂ (i.rep ⟶ X) : ℂ) * i.rep.character g := by
  let d (i : I) := Module.finrank ℂ (i.rep ⟶ X)
  let e := (semisimple ℂ G X).isoSimpleBiproduct ℂ d (fun i => by
    rw [finrank_endomorphism_simple_eq_one,mul_one])
  have h := congrFun (FDRep.char_iso e) g
  change X.character g = (⨁ fun j : (i : I) × Fin (d i) => j.1.rep).character g at h
  rw [character_biproduct,Fintype.sum_sigma] at h
  simpa [d] using h

omit [Fintype G] [Fintype (SimpleClass (FDRep ℂ G))] in
theorem unit_character (g : G) : (𝟙_ R).character g = 1 := by
  change LinearMap.trace ℂ ℂ LinearMap.id = 1
  rw [LinearMap.trace_id,Module.finrank_self,Nat.cast_one]

def evaluation (g : G) : K →+* ℂ :=
  GrothendieckRing.lift (fun X : R => X.character g)
    (fun e => congrFun (FDRep.char_iso e) g)
    (fun S h => by
      rw [character_sum_simples S.X₂,character_sum_simples S.X₁,character_sum_simples S.X₃]
      simp only [fusion_hom_finrank_shortExact ℂ _ S h,Nat.cast_add,add_mul,Finset.sum_add_distrib])
    (fun X Y => congrFun (FDRep.char_tensor X Y) g) (unit_character g)

theorem evaluation_of (g : G) (X : R) : evaluation g (of X) = X.character g :=
  GrothendieckRing.lift_of ..

theorem evaluation_surjective : Function.Surjective (evaluation (G := G)) := by
  intro χ
  by_contra! h
  have z (g : G) := (multifusionBasis ℂ R).character_orthogonality (evaluation g) χ (h g)
  simp only [multifusionBasis_apply,multifusionBasis_dual,evaluation_of] at z
  let := invertibleOfNonzero (show (Nat.card G : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let u := fusionDualClass ℂ (fusionUnitClass (C := R) ℂ)
  have test (j : I) :
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, j.rep.character g * u.rep.character g⁻¹ =
      if j = u then 1 else 0 := by
    rw [FDRep.char_orthonormal,← SimpleClass.of_eq_iff,SimpleClass.of_rep,SimpleClass.of_rep]
  have a : (Nat.card G : ℂ)⁻¹ * ∑ g : G, (∑ i : I,
      i.rep.character g * χ (of (fusionDualClass ℂ i).rep)) * u.rep.character g⁻¹ = 0 := by
    simp only [z,zero_mul,Finset.sum_const_zero,mul_zero]
  simp only [Finset.sum_mul,mul_right_comm (_ : ℂ) (χ _)] at a
  rw [Finset.sum_comm,Finset.mul_sum] at a
  simp only [← Finset.sum_mul,← mul_assoc,test,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at a
  have b : of (fusionDualClass ℂ u).rep = 1 := by
    unfold u
    rw [fusionDualClass_involutive]
    exact (of_iso (fusionUnitClassRepIso ℂ)).trans of_unit
  rw [b,map_one] at a
  exact one_ne_zero a

end CatLib.FiniteGroupRepresentations
