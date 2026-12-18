/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:04:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairIndex
public import CatLib.FusionCategory.Frobenius.PairExceptional
public import CatLib.FusionCategory.Frobenius.FourthCharacter
public import CatLib.FusionCategory.Frobenius.OrbitChannels

/-! # Local fourth roots force a square codegree index -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
open Perron

theorem pair_fourth_square {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (gen : IsTensorGenerator x.rep) (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (sd : x.rep ≅ x.repᘁ) (roots : ∀ z ∈ spectrum p hs x, z^4 = 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ pairEigenvalue x y = (a : ℝ)^2 ∧
      f y ^ 2 / pairEigenvalue x y = (b : ℝ)^2 := by
  have odd := generator_nontrivial x gen two
  obtain ⟨χ,hχ,_,_⟩ := pair_character two odd ne pair sd
  have int := integral_of_local_quadratic p hs x gen (by decide : 2 < 4) (by decide) roots
  obtain ⟨z,hz⟩ := fourth_character_re p hs x roots χ
  rw [hχ,Complex.ofReal_re] at hz
  have he := eigenvalue_pos two odd ne pair sd
  have hp : 0 < z := by exact_mod_cast (hz ▸ Real.sqrt_pos.mpr he : (0 : ℝ) < z)
  have ea : pairEigenvalue x y = (z.toNat : ℝ)^2 := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hp.le,← hz,Real.sq_sqrt he.le]
  have hi := pair_index_integral two odd ne pair sd int.isWeaklyIntegral
  rw [ea,← div_pow,Complex.ofReal_pow] at hi
  obtain ⟨m,hm⟩ := int y.rep
  have py := pos y
  have ha : 0 < z.toNat := by omega
  obtain ⟨b,hb,eb⟩ := integral_nat (a := f y / z.toNat) (by positivity)
    ⟨(m : ℚ) / z.toNat,by simp [f,hm]⟩ (IsIntegral.of_pow (by decide : 0 < 2) hi)
  exact ⟨z.toNat,b,ha,hb,ea,by rw [ea,← div_pow,eb]⟩

/-- A failure with four twists requires a square among the finitely many
indices. The complementary eigenvalue must itself be a square. -/
theorem pair_twist_alternatives (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (gen : IsTensorGenerator x.rep) (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (sd : x.rep ≅ x.repᘁ)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    (IsIntegralFusion (C := C) ℂ ∧ FourthChannels p hs x ∧
      ∃ X Y a b : ℕ, f x ^ 2 = X ∧ f y ^ 2 = Y ∧ b^2 ∈ pairIndices X Y ∧
        pairEigenvalue x y = (a : ℝ)^2 ∧ Y = b^2 * a^2) ∨
    (6 ≤ (spectrum p hs x).card ∧ PairedGram x (bad C x) 6) := by
  rcases channel_alternatives p hs s x sd gen two (center_obstruction_of_failure p hs s x fail)
    (obstruction_of_failure s x 0 fail).outside fail with ⟨roots,int,ch⟩ | h
  · obtain ⟨a,b,_,_,ea,eb⟩ := pair_fourth_square p hs two gen ne pair sd roots
    have weak := int.isWeaklyIntegral
    obtain ⟨X,_,ex⟩ := weak.simple_fpDim_sqrt ℂ x.rep
    obtain ⟨Y,_,ey⟩ := weak.simple_fpDim_sqrt ℂ y.rep
    have hx : f x ^ 2 = X := by rw [f,ex,Real.sq_sqrt (by positivity)]
    have hy : f y ^ 2 = Y := by rw [f,ey,Real.sq_sqrt (by positivity)]
    have odd := generator_nontrivial x gen two
    obtain ⟨n,mem,en,_⟩ := pair_index_of_failure s two odd ne pair sd weak X Y hx hy fail
    have e : n = b^2 := by exact_mod_cast en.symm.trans eb
    refine .inl ⟨int,ch,X,Y,a,b,hx,hy,e ▸ mem,ea,?_⟩
    have eq := (div_eq_iff (eigenvalue_pos two odd ne pair sd).ne').mp eb
    rw [ea,hy] at eq
    exact_mod_cast eq
  exact .inr h

include hs in
theorem of_pair_indices (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (gen : IsTensorGenerator x.rep) (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (sd : x.rep ≅ x.repᘁ) (small : ¬ PairedGram x (bad C x) 6)
    (test : ∀ X Y : ℕ, f x ^ 2 = X → f y ^ 2 = Y → ∀ b : ℕ, b^2 ∉ pairIndices X Y) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  rcases pair_twist_alternatives p hs s two gen ne pair sd fail with
    ⟨_,_,X,Y,_,b,hx,hy,mem,_⟩|⟨_,h⟩
  · exact test X Y hx hy b mem
  exact small h

/-- At any two-label stage below the cutoff the only surviving branch
has at least six twists and the category cannot be weakly integral. -/
theorem pair_large_spectrum (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {n : ℕ} {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (gen : IsTensorGenerator x.rep) (sd : x.rep ≅ x.repᘁ)
    (ne : x ≠ y) (pair : piece C (n+1) x = {x,y})
    (small : mass f ((fusionBasedRingData (C := C) ℂ).upperCentralSeries (n+1)) < 156)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ¬ IsWeaklyIntegralFusion (C := C) ℂ ∧
      6 ≤ (spectrum p hs x).card ∧ PairedGram x (bad C x) 6 := by
  have nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ :=
    fun w => fail (of_small_pair_stage s w (by rw [two]; decide) ne pair small)
  exact ⟨nw,(channels_of_failure p hs s x sd gen two fail).resolve_left
    (fun h => nw h.1.isWeaklyIntegral)⟩

/-- The four-twist branch cannot occur at any two-label stage below 190. -/
theorem pair_six_of_small_stage (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {n : ℕ} {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (gen : IsTensorGenerator x.rep) (sd : x.rep ≅ x.repᘁ)
    (ne : x ≠ y) (pair : piece C (n+1) x = {x,y})
    (small : mass f ((fusionBasedRingData (C := C) ℂ).upperCentralSeries (n+1)) < 190)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    6 ≤ (spectrum p hs x).card ∧ PairedGram x (bad C x) 6 := by
  apply (channels_of_failure p hs s x sd gen two fail).resolve_left
  rintro ⟨int,_⟩
  apply small.not_ge
  apply integral_pair_stage_bound s int.isWeaklyIntegral (by rw [two]; decide) ne pair _ fail
  obtain ⟨m,hm⟩ := int x.rep
  change f x = m at hm
  have hp : 0 < m := by exact_mod_cast (hm ▸ pos x : (0 : ℝ) < m)
  exact ⟨m.toNat,by rw [hm,← Int.cast_natCast,Int.toNat_of_nonneg hp.le]⟩

end CatLib.Frobenius.Tower
