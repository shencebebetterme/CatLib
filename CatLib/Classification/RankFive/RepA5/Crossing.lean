/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:45:59 +08:00
-/
module

public import CatLib.Classification.RankFive.RepA5.Classes
public import CatLib.Classification.RankFive.Integral.UniqueChoices
public import CatLib.Modular.CrossingSpectrum

/-! # The self-crossing of an icosahedral generator

The three summands of the square have dimensions one, three and five.
In a symmetric realization the signs of the crossing have weighted
sum three. This determines the crossing on the given category, without
choosing an equivalence to group representations.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepA5
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

private theorem crossing_signs {a b c : ℂ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1)
    (trace : (3 : ℂ) = a + 3*b + 5*c) :
    a = 1 ∧ b = -1 ∧ c = 1 := by
  rcases sq_eq_one_iff.mp ha with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hb with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hc with rfl | rfl <;> norm_num at trace
  norm_num

local notation "R" => IntegralRule.repA5

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = (R).table)
include h

/-- The alternating part of the square of the degree-three generator
is exactly the degree-three summand. -/
theorem crossing (j : Fin 5) (f : (e j).rep ⟶ (e 1).rep ⊗ (e 1).rep) :
    f ≫ (β_ (e 1).rep (e 1).rep).hom = (if j = 1 then (-1 : ℂ) else 1) • f := by
  let := Fintype.ofEquiv (Fin 5) e
  obtain ⟨r,pos⟩ := (R).exists_positive h
  have tw (i : SimpleClass C) : twistScalar ℂ r i = 1 := by
    let : SymmetricCategory C := { toBraidedCategory := inferInstance, symmetry := symmetric h }
    let := support.unique_pivot h
    rw [(RibbonStructure.subsingleton_of_unique_pivot C).elim r (symmetricRibbon C)]
    exact twistScalar_of_iso _ _ (Iso.refl _) (by rw [one_smul]; rfl)
  have count (k : Fin 5) : fusionMultiplicity ℂ (e 1).rep (e 1).rep (e k).rep =
      (R).table 1 1 k := congrFun (congrFun (congrFun h 1) 1) k
  have small (i : SimpleClass C) : fusionMultiplicity ℂ (e 1).rep (e 1).rep i.rep ≤ 1 := by
    obtain ⟨k,rfl⟩ := e.surjective i
    rw [count]
    exact (by decide : ∀ i : Fin 5, (R).table 1 1 i ≤ 1) k
  obtain ⟨z,act,sq,tr⟩ := crossing_spectrum ℂ r (e 1) small
  have root (k : Fin 5) (hk : 0 < (R).table 1 1 k) : z (e k) ^ 2 = 1 :=
    (sq (e k) ((count k).symm ▸ hk)).trans (tw _)
  have sum : (3 : ℂ) = z (e 0) + 3*z (e 1) + 5*z (e 4) := by
    have d (k : Fin 5) : ribbonSimpleDimensionOver ℂ r (e k) = (R).degrees k := by
      rw [show ribbonSimpleDimensionOver ℂ r (e k) = _ from pos (e k),(R).dimension h]
      simp
    rw [← Equiv.sum_comp e] at tr
    have aux (w : Fin 5 → ℂ)
        (m : (1 : ℂ)^2 * ((R).degrees 1 : ℂ) = ∑ k : Fin 5,
          ((R).table 1 1 k : ℂ) * (w k * ((R).degrees k : ℂ))) :
        (3 : ℂ) = w 0 + 3*w 1 + 5*w 4 := by
      have weights : ∀ k : Fin 5, (R).table 1 1 k = ![1,1,0,0,1] k := by decide
      norm_num [Fin.sum_univ_five,IntegralRule.degrees,weights] at m
      linear_combination m
    apply aux (fun k => z (e k))
    simpa only [count,d,tw] using tr
  obtain ⟨a,b,c⟩ := crossing_signs (root 0 (by decide)) (root 1 (by decide)) (root 4 (by decide)) sum
  have values (k : Fin 5) (hk : 0 < (R).table 1 1 k) :
      z (e k) = (if k = 1 then -1 else 1) := by
    rcases (by decide : ∀ i : Fin 5, 0 < (R).table 1 1 i →
      i = 0 ∨ i = 1 ∨ i = 4) k hk with rfl | rfl | rfl
    · exact a
    · exact b
    · exact c
  by_cases nz : f = 0
  · simp [nz]
  have occ : 0 < fusionMultiplicity ℂ (e 1).rep (e 1).rep (e j).rep :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,nz⟩
  rw [count] at occ
  have eq := act (e j) f
  rwa [tw,one_smul,values j occ] at eq

end CatLib.RankFive.RepA5
