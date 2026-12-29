/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:14:19 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.FrobeniusSchur
public import CatLib.FusionCategory.Center.CharacterProjector
public import CatLib.FusionCategory.Dimension.CharacterEquality

/-! # Parity of the second indicator evaluated by an integral character

Reducing modulo two replaces the indicator on self-dual simple objects
by one. The remaining simple objects form dual pairs with equal values.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory CharacterProjector FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (χ : GrothendieckRing C →+* ℂ)
    {n : ℕ} (hn : dualCodegree χ = n)
    (int : ∀ i : SimpleClass C, ∃ t : ℤ, χ (GrothendieckRing.of i.rep) = t)

include hn int

/-- The indicator sum is an integer congruent to the formal codegree modulo two. -/
theorem indicator_parity :
    ∃ k : ℤ, ∑ i : SimpleClass C, secondIndicator p i.rep * χ (GrothendieckRing.of i.rep) =
      n + 2 * (k : ℂ) := by
  choose t ht using int
  have sign (i : SimpleClass C) : ∃ a : ℤ, secondIndicator p i.rep = a := by
    rcases secondIndicator_simple p i.rep with h|h|h
    · exact ⟨0,h.trans (by simp)⟩
    · exact ⟨1,h.trans (by simp)⟩
    · exact ⟨-1,h.trans (by simp)⟩
  choose a ha using sign
  let q (i : SimpleClass C) := a i * t i - t i ^ 2
  have self (i : SimpleClass C) (h : fusionDualClass ℂ i = i) : (q i : ZMod 2) = 0 := by
    let e := (eqToIso (congrArg SimpleClass.rep h)).symm ≪≫ fusionDualClassRepIso ℂ i
    have s : (a i : ZMod 2) = 1 := by
      rcases secondIndicator_selfDual p i.rep e with g|g
      · have eq : a i = 1 := by exact_mod_cast (ha i).symm.trans g
        simp [eq]
      · have eq : a i = -1 := by exact_mod_cast (ha i).symm.trans g
        simp [eq,ZMod.neg_eq_self_mod_two]
    simp [q,s,show ∀ x : ZMod 2, x ^ 2 = x by decide]
  have other (i : SimpleClass C) (h : fusionDualClass ℂ i ≠ i) : a i = 0 := by
    have zero := secondIndicator_of_not_selfDual p i.rep (fun ⟨e⟩ =>
      h (SimpleClass.eq_of_iso (fusionDualClassRepIso ℂ i ≪≫ e.symm)))
    exact_mod_cast (ha i).symm.trans zero
  have even : (2 : ℤ) ∣ ∑ i, q i := by
    rw [← show ((2 : ℕ) : ℤ) = 2 by rfl,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sum]
    refine Finset.sum_involution (fun i _ => fusionDualClass ℂ i) ?_
      (fun i _ ne h => ne (self i h)) (fun _ _ => Finset.mem_univ _)
      (fun i _ => fusionDualClass_involutive ℂ i)
    intro i _
    by_cases h : fusionDualClass ℂ i = i
    · simp only [h,self i h,add_zero]
    have u : t (fusionDualClass ℂ i) = t i := by
      apply Int.cast_injective (α := ℂ)
      rw [← ht,GrothendieckRing.of_iso (fusionDualClassRepIso ℂ i),
        character_dual_eq_conjugate,ht]
      simp
    have g : fusionDualClass ℂ (fusionDualClass ℂ i) ≠ fusionDualClass ℂ i := by
      rw [fusionDualClass_involutive ℂ i]
      exact Ne.symm h
    rw [← eq_neg_iff_add_eq_zero,ZMod.neg_eq_self_mod_two]
    simp only [q,other i h,other _ g,u]
  obtain ⟨k,hk⟩ := even
  refine ⟨k,?_⟩
  have h := congrArg (Int.cast (R := ℂ)) hk
  simp only [q,Int.cast_sum,Int.cast_mul,Int.cast_sub,Int.cast_pow,Finset.sum_sub_distrib,
    Int.cast_ofNat] at h
  rw [← hn,dualCodegree]
  apply sub_eq_iff_eq_add'.mp
  refine Eq.trans ?_ h
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ha,ht]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [character_dual_eq_conjugate,ht,map_intCast,pow_two]

/-- A row of even codegree contributes an even integer to the indicator sum. -/
theorem indicator_even (he : Even n) :
    ∃ k : ℤ, ∑ i : SimpleClass C, secondIndicator p i.rep * χ (GrothendieckRing.of i.rep) =
      2 * (k : ℂ) := by
  obtain ⟨k,hk⟩ := indicator_parity p χ hn int
  obtain ⟨m,rfl⟩ := he
  refine ⟨(m : ℤ) + k,?_⟩
  rw [hk]
  push_cast
  ring

end CatLib
