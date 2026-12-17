/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:27:56 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.TransparentRow
public import CatLib.FusionCategory.Dimension.BurnsideSubcategory
public import CatLib.FusionCategory.SuperWitt.PrimePowerDescent
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
public import CatLib.CategoryTheory.Monoidal.InvertibleMap
public import CatLib.NumberTheory.PrimeWeightOutside

/-! # A nontransparent link of weight prime to an odd prime (EGNO 9.15.6) -/

@[expose] public section
noncomputable section
namespace CatLib.SuperCenter
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] (s : SuperCenter ℂ C)

include s in
/-- When one weight is a positive power of an odd prime, the other
weight can be chosen prime to it and outside the symmetric center.
The two transparent labels contribute 2, which cannot vanish modulo p. -/
theorem exists_nontransparent_prime_to_partner (integral : IsIntegralFusion (C := C) ℂ)
    {p a : ℕ} (hp : p.Prime) (odd : 2 < p) (ha : 0 < a) (i : SimpleClass C)
    (hi : fusionFPDim ℂ i.rep = (p ^ a : ℕ)) :
    ∃ j : SimpleClass C, (¬ ∀ Y, Centralizes j.rep Y) ∧
      (∃ n : ℕ, fusionFPDim ℂ j.rep = n ∧ ¬ p ∣ n) ∧ ProjectivelyCentralizes ℂ i.rep j.rep := by
  classical
  let := SimpleClass.fintype ℂ C
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let L := s.F.obj (SVec.oddLine ℂ)
  have inv : IsTensorInvertible L := (SVec.oddLine_invertible ℂ).map s.F
  let := inv.simple
  let u := fusionUnitClass (C := C) ℂ
  let o := SimpleClass.of L
  have eo : o.rep ≅ L := SimpleClass.repOfIso L
  have eu : u.rep ≅ 𝟙_ C := fusionUnitClassRepIso ℂ
  have ne : u ≠ o := by
    intro eq
    have f : L ≅ 𝟙_ C := eo.symm ≪≫ eqToIso (congrArg SimpleClass.rep eq.symm) ≪≫ eu
    exact SVec.oddLine_not_unit ℂ ⟨s.ff.preimageIso (f ≪≫ Functor.Monoidal.εIso s.F)⟩
  let t : Finset (SimpleClass C) := {u,o}
  have isTr (j) : j ∈ t ↔ ∀ Y, Centralizes j.rep Y := by
    constructor
    · intro mem
      have h : s.F.essImage j.rep := by
        rcases (show j = u ∨ j = o by simpa [t] using mem) with rfl | rfl
        · exact ⟨𝟙_ _,⟨(Functor.Monoidal.εIso s.F).symm ≪≫ eu.symm⟩⟩
        · exact ⟨_,⟨eo.symm⟩⟩
      exact (s.transparent _).mp h
    · intro h
      rcases s.simple_iso_unit_or_odd j.rep h with unit | line
      · have eq : j = u := j.of_rep.symm.trans (SimpleClass.of_eq_iff.mpr unit)
        simp [t,eq]
      · have eq : j = o := j.of_rep.symm.trans (SimpleClass.of_eq_iff.mpr line)
        simp [t,eq]
  obtain ⟨r,pr,dichotomy⟩ := integral_coprime_link integral
  have natdim (j : SimpleClass C) : ∃ n : ℕ, fusionFPDim ℂ j.rep = n := by
    obtain ⟨z,h⟩ := integral j.rep
    have pos : 0 < z := by exact_mod_cast (h ▸ fusionFPDim_rep_pos ℂ j)
    exact ⟨z.toNat,h.trans (by exact_mod_cast (Int.toNat_of_nonneg pos.le).symm)⟩
  choose d hd using natdim
  have dim (j) : ribbonSimpleDimensionOver ℂ r j = (d j : ℂ) := (pr j).trans (by exact_mod_cast hd j)
  have nz (j) : (d j : ℂ) ≠ 0 := dim j ▸ ribbonSimpleDimensionOver_ne_zero ℂ r j
  have one (j) (h : j ∈ t) : d j = 1 := by
    apply Nat.cast_injective (R := ℝ)
    rw [← hd]
    rcases (show j = u ∨ j = o by simpa [t] using h) with rfl | rfl
    · rw [fusionFPDim_iso ℂ eu,fusionFPDim_unit,Nat.cast_one]
    · rw [fusionFPDim_rep_of_invertible ℂ o (inv.of_iso eo.symm),Nat.cast_one]
  have outside : ¬ ∀ Y, Centralizes i.rep Y := by
    intro h
    have small := one i ((isTr i).mpr h)
    have bad : d i = p^a := by exact_mod_cast (hd i).symm.trans hi
    exact (ne_of_gt (one_lt_pow₀ hp.one_lt ha.ne')) (bad ▸ small)
  let x (j) := r.sMatrix ℂ i j / (d i : ℂ)
  have alg (j) : IsIntegral ℤ (x j) := by
    simpa only [x,dim] using hopfLinkRatio_isIntegral_over ℂ r i j
  have mass : ∑ j ∈ t, (d j : ℂ) * x j = 2 := by
    have each (j) (h : j ∈ t) : (d j : ℂ) * x j = 1 := by
      have link := r.sMatrix_of_centralizes ℂ i j (((isTr j).mp h i.rep).symm)
      change _ = ribbonSimpleDimensionOver ℂ r i * ribbonSimpleDimensionOver ℂ r j at link
      rw [dim i, dim j] at link
      simp [x,link,one j h,div_self (nz i)]
    rw [Finset.sum_congr rfl each]
    simp [t,ne]
  have zero := ribbonRowSum_of_not_transparent r i outside
  simp only [dim] at zero
  obtain ⟨j,out,cp,nzj⟩ := exists_prime_to_weight_outside hp.ne_zero
    (n := 2) (fun h => (not_le_of_gt odd) (Nat.le_of_dvd (by decide) h)) t d x alg (by exact_mod_cast mass) zero
  refine ⟨j,(isTr j).not.mp out,⟨d j,hd j,cp⟩,?_⟩
  exact (dichotomy i j _ _ hi (hd j) ((hp.coprime_iff_not_dvd.mpr cp).pow_left a)).resolve_right
    fun z => nzj (by simp [x,z])

/-- If all the invertibles are transparent, the original prime-power
simple and the entire super center lie in one proper fusion subcategory.
This is the reduction to a smaller category in the case B = sVec. -/
theorem exists_proper_containing_prime_power (integral : IsIntegralFusion (C := C) ℂ)
    (pointed : ∀ j : SimpleClass C, IsTensorInvertible j.rep → ∀ V, Centralizes j.rep V)
    {p a : ℕ} (hp : p.Prime) (odd : 2 < p) (ha : 0 < a) (i : SimpleClass C)
    (hi : fusionFPDim ℂ i.rep = (p ^ a : ℕ)) :
    ∃ D : ClosedSimpleClasses ℂ C, D < ⊤ ∧ D.mem i ∧ s.F.essImage ≤ D.property := by
  obtain ⟨j,outside,_,pc⟩ := s.exists_nontransparent_prime_to_partner integral hp odd ha i hi
  obtain ⟨D,lt,mem,inc⟩ := s.exists_proper_containing_of_projective_partner i.rep j.rep
    (fun inv => outside (pointed j inv)) pc
  exact ⟨D,lt,(D.simple_rep i).mp mem,inc⟩

end CatLib.SuperCenter
