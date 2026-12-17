/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:38:42 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.CenterTransfer
public import CatLib.FusionCategory.SuperWitt.PrimePowerTannakian

/-! # Tannakian subcategories in slightly degenerate categories

Apply the prime-power argument in a complex model preserving the
Müger center, then transfer the subcategory by Deligne's positivity
criterion. The two-invertible case follows by finding an odd simple
outside the center and applying dimension divisibility.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type 1} [Category.{0} C] [BraidedFusionCategory k C]

/-- In an integral braided fusion category the dimension of every simple
divides the dimension of the category, even in the degenerate case. -/
theorem IsIntegralFusion.simple_dimension_dvd_of_charZero (h : IsIntegralFusion (C := C) k)
    {N d : ℕ} (total : fusionGlobalFPDim (C := C) k = N) (i : SimpleClass C)
    (dim : fusionFPDim k i.rep = d) : d ∣ N := by
  obtain ⟨D,c,f,⟨r⟩⟩ := BraidedFusionCategory.exists_complex_form k C
  exact (r.integral h).simple_dimension_dvd (r.globalFPDim.symm.trans total)
    (r.labels i) ((r.fpDim i).symm.trans dim)

namespace SuperCenter
variable (s : SuperCenter k C) (integral : IsIntegralFusion (C := C) k)
include s integral

/-- EGNO 9.15.6. A noninvertible simple of odd prime-power dimension
forces a nontrivial Tannakian subcategory. -/
theorem exists_tannakian_of_prime_power_of_charZero
    {p a : ℕ} (prime : p.Prime) (odd : 2 < p) (pos : 0 < a)
    (i : SimpleClass C) (dim : fusionFPDim k i.rep = (p^a : ℕ)) :
    HasNontrivialTannakianSubcategory k C := by
  obtain ⟨D,c,f,⟨r⟩⟩ := BraidedFusionCategory.exists_complex_form k C
  apply r.tannakian
  rcases r.slight_or_tannakian s with slight | tan
  · obtain ⟨t⟩ := (show Nonempty (SuperCenter ℂ D) from slight)
    exact t.exists_tannakian_of_prime_power (r.integral integral) prime odd pos
      (r.labels i) ((r.fpDim i).symm.trans dim)
  · exact tan

/-- EGNO 9.15.8. Both exponents may vanish individually. -/
theorem exists_tannakian_of_two_invertibles_of_charZero
    (large : 2 < fusionGlobalFPDim (C := C) k)
    {q a b : ℕ} (hq : q.Prime) (odd : 2 < q)
    (total : fusionGlobalFPDim (C := C) k = (2 ^ a * q ^ b : ℕ))
    (two : Nat.card (Skeleton C)ˣ = 2) : HasNontrivialTannakianSubcategory k C := by
  let := SimpleClass.fintype k C
  obtain ⟨i,d,hd,dim,outside⟩ := s.exists_odd_simple_outside_center integral large
  obtain ⟨e,_,eq⟩ := (Nat.dvd_prime_pow hq).mp
    ((hd.coprime_two_right.pow_right a).dvd_of_dvd_mul_left
      (integral.simple_dimension_dvd_of_charZero total i dim))
  apply s.exists_tannakian_of_prime_power_of_charZero integral hq odd (a := e) _ i (eq ▸ dim)
  apply Nat.pos_of_ne_zero
  rintro rfl
  exact outside (s.invertible_is_transparent_of_card_two two
    (tensorInvertible_of_fusionFPDim_sq k i (by simp [dim,eq])))

end SuperCenter
end CatLib
