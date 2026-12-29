/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:01:55 +08:00
-/
module

public import CatLib.Classification.RankFive.KleinTwenty.Profile
public import CatLib.FusionCategory.Center.RelativeInductionWeight
public import CatLib.FusionCategory.Grothendieck.SimpleMultiplicity
public import CatLib.FusionCategory.Sphericalization.PositivePivot

/-! # Lifting all four invertibles to the center at dimension twenty

The simple over the negative character contains all four lines exactly
once. Removing this common summand leaves a column of squared norm four
whose overlap with induction of the exceptional simple is three. Thus
some summand lies over just the prescribed line, with multiplicity one.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.KleinTwenty
open CategoryTheory MonoidalCategory ClosedSimpleClasses FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000

local notation "T" => Integral.Residual.klein20.record.rule
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = T)

local notation "I" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "X" => e 4
local notation "P" => invertibles ℂ C
local notation "L" => SimpleClass (Center C)
local notation "Z" => invertibles ℂ (Center C)
open Restriction InducedUnit Finset

/-- Four squares in a nonnegative integral column, with overlap three,
force a unit entry that avoids the other column. -/
private theorem singleton {B : Type*} (s : Finset B) (m n : B → ℕ)
    (norm : ∑ b ∈ s, m b * m b = 4) (overlap : ∑ b ∈ s, m b * n b = 3) :
    ∃ b ∈ s, m b = 1 ∧ n b = 0 := by
  have bound (b : B) (hb : b ∈ s) : m b ≤ 1 := by
    by_contra! big
    rw [← add_sum_erase _ _ hb] at norm overlap
    have le : 4 ≤ m b * m b := by nlinarith
    have two : m b = 2 := by nlinarith [show m b * m b ≤ 4 by omega]
    have rest : ∑ c ∈ s.erase b, m c * m c = 0 := by omega
    have zero (c : B) (hc : c ∈ s.erase b) : m c * n c = 0 := by
      have eq := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp rest c hc
      simp only [mul_eq_zero,or_self] at eq
      rw [eq,zero_mul]
    rw [sum_eq_zero zero,two] at overlap
    omega
  by_contra! miss
  have lt : ∑ b ∈ s, m b * m b ≤ ∑ b ∈ s, m b * n b := by
    apply sum_le_sum
    intro b hb
    by_cases nz : m b = 1
    · have := miss b hb nz
      rw [nz,one_mul,one_mul]
      omega
    rw [show m b = 0 by have := bound b hb; omega,zero_mul,zero_mul]
  omega

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))]
    {b : SimpleClass (Center C)} (hb : ∀ g : SimpleClass C, g ≠ e 4 → coeff b g = 1)
include h

theorem negative :
    ∃ (π : PivotalStructure C), π.IsSpherical ∧
      (∀ i : I, pivotalDimension ℂ π i.rep = (fusionFPDim ℂ i.rep : ℂ)) ∧
      ∃ b : L, Line π b (near h).negativeCharacter ∧ coeff b (X) = 0 ∧
        ∀ g : I, g ≠ X → coeff b g = 1 := by
  have wi : IsWeaklyIntegralFusion (C := C) ℂ := ⟨20,by rw [total h]; norm_num⟩
  obtain ⟨π,hs,hp,b,⟨line,zero,dim⟩,_⟩ := (near h).weak_negative_summand wi
  refine ⟨π,hs,hp,b,line,zero,?_⟩
  rw [← (near h).mass,ordinary_mass h,exceptional h] at dim
  have sum : ∑ i ∈ univ.erase (X), coeff b i = 4 := by
    rw [fusionFPDim_sum_simples,← sum_erase_add _ _ (mem_univ (X))] at dim
    change 4 * ((∑ i ∈ univ.erase (X), (coeff b i : ℝ) * fusionFPDim ℂ i.rep) +
      (coeff b (X) : ℝ) * _) = _ at dim
    have simple (i : I) (hi : i ∈ univ.erase (X)) :
        (coeff b i : ℝ) * fusionFPDim ℂ i.rep = coeff b i := by
      rw [dimension_one h i (mem_erase.mp hi).1,mul_one]
    rw [zero,Nat.cast_zero,zero_mul,add_zero,sum_congr rfl simple,← Nat.cast_sum] at dim
    exact_mod_cast (show ((∑ i ∈ univ.erase (X), coeff b i : ℕ) : ℝ) = 4 by linarith)
  have uu : (u) ≠ X := fun eq => (by decide : (0 : Fin 5) ≠ 4)
    (e.injective ((unit h).trans eq))
  have bound (j : I) (hj : j ∈ univ.erase (X)) : coeff b j ≤ 1 := by
    by_cases eq : j = u
    · rw [eq]
      exact line.one.le
    have q := gram h u j uu
    rw [ite_eq_right (mem_erase.mp hj).1,ite_eq_right (Ne.symm eq)] at q
    have le := (single_le_sum (f := fun y : L => coeff y u * coeff y j)
      (fun _ _ => Nat.zero_le _) (mem_univ b)).trans q.le
    rwa [show coeff b u = 1 from line.one,one_mul] at le
  have eq : (∑ i ∈ univ.erase (X), coeff b i) = ∑ _i ∈ univ.erase (X), (1:ℕ) := by
    rw [sum]
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ _),card_univ,rank e]
  exact fun g hg => (sum_eq_sum_iff_of_le bound).mp eq g (mem_erase.mpr ⟨hg,mem_univ _⟩)

include hb

theorem unique_overlap {i j : I} (hi : i ≠ X) (hj : j ≠ X) (ne : i ≠ j)
    {c : L} (ci : coeff c i ≠ 0) (cj : coeff c j ≠ 0) : c = b := by
  by_contra nc
  have q := gram h i j hi
  rw [ite_eq_right hj,ite_eq_right ne,← add_sum_erase _ _ (mem_univ b),hb i hi,hb j hj,one_mul,
    Nat.add_eq_left] at q
  exact mul_ne_zero ci cj ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp q c
    (mem_erase.mpr ⟨nc,mem_univ _⟩))

theorem lift (zero : coeff b (X) = 0) (g : I) (hg : g ≠ X) :
    ∃ c : L, IsTensorInvertible c.rep ∧ Nonempty (c.rep.1 ≅ g.rep) := by
  have n := gram h g g hg
  have o := gram h g (X) hg
  rw [ite_eq_right hg,ite_eq_left rfl,← add_sum_erase _ _ (mem_univ b),hb g hg] at n
  rw [ite_eq_left rfl,← add_sum_erase _ _ (mem_univ b),zero,mul_zero,zero_add] at o
  obtain ⟨c,hc,one,van⟩ := singleton (univ.erase b) (fun c => coeff c g) (fun c => coeff c (X))
    (by omega) o

  have iso : Nonempty (c.rep.1 ≅ g.rep) := by
    apply iso_of_simple_multiplicities ℂ
    intro i
    change coeff c i = _
    split
    · next eq => exact eq ▸ one
    · next ne =>
      by_cases eq : i = X
      · exact eq.symm ▸ van
      by_contra nz
      exact (mem_erase.mp hc).1 (unique_overlap h hb eq hg ne nz (by rw [one]; decide))
  refine ⟨c,tensorInvertible_of_fusionFPDim_sq ℂ c ?_,iso⟩
  obtain ⟨w⟩ := iso
  rw [← fpDim_center_underlying,fusionFPDim_iso ℂ w,dimension_one h _ hg,one_pow]

end CatLib.RankFive.KleinTwenty
