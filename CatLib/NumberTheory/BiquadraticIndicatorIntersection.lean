/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:41:27 +08:00
-/
module

public import CatLib.NumberTheory.CubicTwistLifts
public import CatLib.NumberTheory.RealCyclotomicIntersection

/-! # Cyclotomic intersections for the exceptional biquadratic field -/

@[expose] public section
noncomputable section
namespace CatLib
open IntermediateField Complex
open scoped ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false

/-- The compositum of the two indicator fields contains a primitive root
of the least common multiple of their orders. -/
theorem indicatorValueField_sup {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    indicatorValueField ℂ m ⊔ indicatorValueField ℂ n =
      indicatorValueField ℂ (m.lcm n) := by
  let J := indicatorValueField ℂ m ⊔ indicatorValueField ℂ n
  refine le_antisymm (sup_le (indicatorValueField_le_of_dvd (Nat.dvd_lcm_left ..))
    (indicatorValueField_le_of_dvd (Nat.dvd_lcm_right ..))) ?_
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero (m.lcm n) := ⟨Nat.lcm_ne_zero hm.ne' hn.ne'⟩
  obtain ⟨a,ha⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ m
  obtain ⟨b,hb⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ n
  have ra : a ∈ J := (show indicatorValueField ℂ m ≤ J from le_sup_left)
    (subset_adjoin ℚ _ ha.pow_eq_one)
  have rb : b ∈ J := (show indicatorValueField ℂ n ≤ J from le_sup_right)
    (subset_adjoin ℚ _ hb.pow_eq_one)
  have root := ha.pow_mul_pow_lcm hb hm.ne' hn.ne'
  apply adjoin_le_iff.mpr
  intro z hz
  obtain ⟨k,_,rfl⟩ := root.eq_pow_of_pow_eq_one (show z^(m.lcm n)=1 from hz)
  exact J.toSubalgebra.pow_mem
    (J.mul_mem (J.toSubalgebra.pow_mem ra _) (J.toSubalgebra.pow_mem rb _)) k

/-- Multiplying the degree bound for a compositum over its intersection
by the square of the intersection degree gives the absolute degree bound. -/
private theorem compositum_intersection_degree (A B : IntermediateField ℚ ℂ) :
    Module.finrank ℚ ↥(A ⊔ B) * Module.finrank ℚ ↥(A ⊓ B) ≤
      Module.finrank ℚ A * Module.finrank ℚ B := by
  let I := A ⊓ B
  have left : I ≤ A := inf_le_left
  have right : I ≤ B := inf_le_right
  have h := IntermediateField.finrank_sup_le (extendScalars left) (extendScalars right)
  rw [extendScalars_sup] at h
  have tower (X : IntermediateField ℚ ℂ) (hx : I ≤ X) :
      Module.finrank ℚ I * Module.finrank I (extendScalars hx) = Module.finrank ℚ X :=
    Module.finrank_mul_finrank ℚ I (extendScalars hx)
  rw [←tower A left,←tower B right,←tower (A ⊔ B) (le_sup_of_le_left left)]
  change (_ * _) * Module.finrank ℚ I ≤ (_ * _) * (_ * _)
  calc
    _ = (Module.finrank ℚ I)^2 * Module.finrank I (extendScalars (le_sup_of_le_left left : I ≤ A ⊔ B)) := by ring
    _ ≤ (Module.finrank ℚ I)^2 *
        (Module.finrank I (extendScalars left) * Module.finrank I (extendScalars right)) :=
      Nat.mul_le_mul_left _ h
    _ = _ := by ring

/-- For an odd conductor prime to five, the intersection of the order-40
field with the order-`4m` field is precisely the Gaussian field. -/
theorem indicator_forty_inter_four_mul {m : ℕ} (hm : 0 < m) (cop : Nat.Coprime 40 m) :
    indicatorValueField ℂ 40 ⊓ indicatorValueField ℂ (4*m) = indicatorValueField ℂ 4 := by
  let A := indicatorValueField ℂ 40
  let B := indicatorValueField ℂ (4*m)
  let H := A ⊓ B
  have cop4 : Nat.Coprime 4 m := cop.coprime_dvd_left (by decide)
  have big : indicatorValueField ℂ (40*m) ≤ A ⊔ B := by
    rw [←cop.lcm_eq_mul,←indicatorValueField_sup (by decide : 0 < 40) hm]
    exact sup_le_sup_left (indicatorValueField_le_of_dvd (dvd_mul_left m 4)) A
  have small : indicatorValueField ℂ 4 ≤ H := le_inf
    (indicatorValueField_le_of_dvd (by decide : 4 ∣ 40))
    (indicatorValueField_le_of_dvd (dvd_mul_right 4 m))
  let : FiniteDimensional ℚ A := FiniteDimensional.of_finrank_pos
    (by change 0 < Module.finrank ℚ (indicatorValueField ℂ 40); rw [indicatorValueField_degree (by decide)]; decide)
  let : FiniteDimensional ℚ B := FiniteDimensional.of_finrank_pos
    (by change 0 < Module.finrank ℚ (indicatorValueField ℂ (4*m))
        rw [indicatorValueField_degree (by positivity)]; exact Nat.totient_pos.mpr (by positivity))
  let : FiniteDimensional ℚ H := Module.Finite.of_injective
    (inclusion (show H ≤ A from inf_le_left)).toLinearMap (inclusion inf_le_left).injective
  have lower := IntermediateField.finrank_le_of_le_right big
  have bound := (Nat.mul_le_mul_right (Module.finrank ℚ H) lower).trans (compositum_intersection_degree A B)
  change Module.finrank ℚ (indicatorValueField ℂ (40*m)) * Module.finrank ℚ H ≤
    Module.finrank ℚ (indicatorValueField ℂ 40) * Module.finrank ℚ (indicatorValueField ℂ (4*m)) at bound
  rw [indicatorValueField_degree (by positivity),indicatorValueField_degree (by decide),
    indicatorValueField_degree (by positivity),Nat.totient_mul cop,Nat.totient_mul cop4] at bound
  change (16 * m.totient) * Module.finrank ℚ H ≤ 16 * (2 * m.totient) at bound
  have upper : Module.finrank ℚ H ≤ 2 := by
    apply Nat.le_of_mul_le_mul_left (c:=16*m.totient)
    · simpa [mul_comm,mul_left_comm,mul_assoc] using bound
    · exact Nat.mul_pos (by decide) (Nat.totient_pos.mpr hm)
  apply (IntermediateField.eq_of_le_of_finrank_le small _).symm
  rwa [indicatorValueField_degree (by decide : 0 < 4),show Nat.totient 4=2 by decide]

private theorem odd_part {n : ℕ} (five : ¬5∣n) (eight : ¬8∣n) :
    ∃ m : ℕ, 0 < m ∧ Nat.Coprime 40 m ∧ n ∣ 4*m := by
  have aux {m : ℕ} (two : ¬2∣m) (noFive : ¬5∣m) : Nat.Coprime 40 m := by
    rw [show 40=2^3*5 by decide,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (by decide)]
    exact ⟨Nat.prime_two.coprime_iff_not_dvd.mpr two,(by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr noFive⟩
  by_cases h : 4 ∣ n
  · obtain ⟨m,rfl⟩ := h
    exact ⟨m,by omega,aux (by omega) (by omega),dvd_refl _⟩
  by_cases h' : 2 ∣ n
  · obtain ⟨m,rfl⟩ := h'
    exact ⟨m,by omega,aux (by omega) (by omega),⟨2,by ring⟩⟩
  exact ⟨n,by omega,aux h' five,dvd_mul_left n 4⟩

/-- The trace of a primitive eighth root generates the real quadratic
subfield of its cyclotomic field. -/
theorem sqrt_two_mem_indicator : (Real.sqrt 2 : ℂ) ∈ indicatorValueField ℂ 8 := by
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ 8
  let J := indicatorValueField ℂ 8
  have mem : z ∈ J := subset_adjoin ℚ _ hz.pow_eq_one
  have nz : z ≠ 0 := (hz.isUnit (by decide)).ne_zero
  have four : z^4 = -1 := by
    have sq : (z^4)^2 = (1 : ℂ)^2 := by rw [←pow_mul,hz.pow_eq_one,one_pow]
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_left
    intro bad
    have := hz.dvd_of_pow_eq_one 4 bad
    omega
  have eq : (z+z⁻¹)^2 = (Real.sqrt 2 : ℂ)^2 := by
    rw [show (Real.sqrt 2 : ℂ)^2=2 by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    field_simp
    linear_combination four
  have sum := J.add_mem mem (J.inv_mem mem)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with pos|neg
  · exact pos ▸ sum
  · exact (show (Real.sqrt 2 : ℂ) = -(z+z⁻¹) by rw [neg,neg_neg]) ▸ J.neg_mem sum

/-- The exceptional totally real biquadratic field intersects the indicator
field trivially whenever its conductor is divisible by neither five nor eight. -/
theorem biquadratic_indicator_intersection {n : ℕ} (five : ¬5∣n) (eight : ¬8∣n) :
    adjoin ℚ {(Real.sqrt 2:ℂ),(Real.sqrt 5:ℂ)} ⊓ indicatorValueField ℂ n = ⊥ := by
  let K := adjoin ℚ {(Real.sqrt 2:ℂ),(Real.sqrt 5:ℂ)}
  let H := K ⊓ indicatorValueField ℂ n
  obtain ⟨m,hm,cop,div⟩ := odd_part five eight
  have sub : K ≤ indicatorValueField ℂ 40 := by
    apply adjoin_le_iff.mpr
    exact Set.insert_subset ((indicatorValueField_le_of_dvd (by decide : 8∣40)) sqrt_two_mem_indicator)
      (Set.singleton_subset_iff.mpr ((indicatorValueField_le_of_dvd (by decide : 5∣40)) sqrt_five_mem_indicator))
  have gaussian : H ≤ indicatorValueField ℂ 4 := (inf_le_inf sub (indicatorValueField_le_of_dvd div)).trans
    (indicator_forty_inter_four_mul hm cop).le
  let R := (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange
  have isReal : K ≤ R := adjoin_le_iff.mpr (Set.insert_subset ⟨Real.sqrt 2,rfl⟩
    (Set.singleton_subset_iff.mpr ⟨Real.sqrt 5,rfl⟩))
  have twice := twice_real_degree_dvd_totient H (by decide : 2<4) gaussian (fun x hx => by
    obtain ⟨r,hr⟩ := isReal hx.1
    exact hr ▸ Complex.conj_ofReal r)
  change 2 * Module.finrank ℚ H ∣ 2 at twice
  have pos : 0 < Module.finrank ℚ H := by
    let : FiniteDimensional ℚ (indicatorValueField ℂ 4) := FiniteDimensional.of_finrank_pos
      (by rw [indicatorValueField_degree (by decide)]; decide)
    let : FiniteDimensional ℚ H := Module.Finite.of_injective (inclusion gaussian).toLinearMap
      (inclusion gaussian).injective
    exact Module.finrank_pos
  have upper := Nat.le_of_dvd (by decide : 0<2) twice
  apply finrank_eq_one_iff.mp
  change Module.finrank ℚ H=1
  omega

end CatLib
