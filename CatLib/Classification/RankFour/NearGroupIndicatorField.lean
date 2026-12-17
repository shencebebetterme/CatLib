/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:49:42 +08:00
-/
module

public import CatLib.NumberTheory.QuadraticRadical
public import CatLib.NumberTheory.FiniteGaloisAverage
public import CatLib.NumberTheory.FixedIntegers
public import CatLib.NumberTheory.BiquadraticIndicatorIntersection
public import Mathlib.Tactic.NormNum.IsSquare

/-! # The near-group discriminant and the first eleven indicator fields -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open IntermediateField Complex Polynomial
open scoped IntermediateField ComplexConjugate
set_option backward.isDefEq.respectTransparency false

private theorem nonsquare_multiple (k b : ℕ) (hb : b=1 ∨ b=2 ∨ b=5) :
    ¬ IsSquare (b*((3*k)^2+12)) := by
  rintro ⟨u,eq⟩
  have lower := congrArg (·%9) eq
  have d : (3*k)^2+12=9*(k^2+1)+3 := by ring
  rw [d,Nat.mul_add,Nat.mul_mod u u] at lower
  have r : (b*(9*(k^2+1))+b*3)%9=(b*3)%9 := by
    rw [show b*(9*(k^2+1))=9*(b*(k^2+1)) by ring,Nat.mul_add_mod]
  rw [r] at lower
  have range := Nat.mod_lt u (by decide : 0<9)
  generalize u%9=v at lower range
  rcases hb with rfl|rfl|rfl <;> interval_cases v <;> norm_num at lower

/-- The near-group discriminant has an irrational square root and generates
a quadratic field whenever the coefficient is divisible by three. -/
theorem nearGroup_radical_degree (k : ℕ) :
    let z := (Real.sqrt (((3*k)^2+12:ℕ):ℝ) : ℂ)
    (∀ q : ℚ, (q:ℂ)≠z) ∧ Module.finrank ℚ ℚ⟮z⟯=2 := by
  let Δ := (3*k)^2+12
  intro z
  let K := ℚ⟮z⟯
  have sq : z^2=(Δ:ℂ) := by dsimp [z]; exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg Δ)
  have ns : ¬IsSquare Δ := by simpa [Δ] using nonsquare_multiple k 1 (Or.inl rfl)
  have irr (q : ℚ) : (q:ℂ) ≠ z := by
    intro eq
    apply ns
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨q,?_⟩
    apply Rat.cast_injective (α:=ℂ)
    push_cast
    rw [eq,←sq,pow_two]
  let P : ℚ[X] := X^2-C (Δ:ℚ)
  have mon : P.Monic := monic_X_pow_sub_C _ (by decide : 2≠0)
  have root : aeval z P=0 := by simpa [P] using sub_eq_zero.mpr sq
  have int : IsIntegral ℚ z := ⟨P,mon,root⟩
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional int
  have two : Module.finrank ℚ K=2 := by
    change Module.finrank ℚ ℚ⟮z⟯=2
    rw [adjoin.finrank int]
    apply le_antisymm
    · have deg : P.natDegree=2 := by dsimp [P]; compute_degree; norm_num
      exact (natDegree_le_of_dvd (minpoly.dvd ℚ z root) mon.ne_zero).trans deg.le
    · exact (minpoly.two_le_natDegree_iff int).mpr fun ⟨q,hq⟩ => irr q hq
  exact ⟨irr,two⟩

/-- The quadratic field of the positive or negative root of the near-group
dimension equation is disjoint from the indicator fields through order eleven. -/
theorem nearGroup_indicator_disjoint (k n : ℕ) (lo : 0<n) (hi : n≤11) :
    ℚ⟮(Real.sqrt (((3*k)^2+12:ℕ):ℝ) : ℂ)⟯ ⊓ indicatorValueField ℂ n = ⊥ := by
  let Δ := (3*k)^2+12
  let z := (Real.sqrt (Δ:ℝ) : ℂ)
  let K := ℚ⟮z⟯
  let J := indicatorValueField ℂ n
  let H := K ⊓ J
  have sq : z^2=(Δ:ℂ) := by dsimp [z]; exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg Δ)
  obtain ⟨irr,two⟩ := nearGroup_radical_degree k
  change Module.finrank ℚ K=2 at two
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (two ▸ by decide)
  have excludes (b : ℕ) (hb : b=2 ∨ b=5) : (Real.sqrt (b:ℝ):ℂ) ∉ K := by
    intro mem
    have eq : (Real.sqrt (b:ℝ):ℂ)^2=((b:ℚ):ℂ) := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg b)
    have zsq : z^2=((Δ:ℚ):ℂ) := by exact_mod_cast sq
    rcases square_class_of_mem_radical zsq irr eq mem with bad|bad
    · have bad' := Rat.isSquare_natCast_iff.mp bad
      rcases hb with rfl|rfl <;> norm_num at bad'
    · apply nonsquare_multiple k b (Or.inr hb)
      apply Rat.isSquare_natCast_iff.mp
      simpa [Δ,mul_comm] using bad
  let R := (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange
  have into : K ≤ R := adjoin_simple_le_iff.mpr ⟨Real.sqrt (Δ:ℝ),rfl⟩
  have re (x : ℂ) (hx : x∈R) : conj x=x := by
    obtain ⟨r,hr⟩ := hx
    change (r:ℂ)=x at hr
    rw [←hr,Complex.conj_ofReal]
  let : FiniteDimensional ℚ H := Module.Finite.of_injective (inclusion (show H≤K from inf_le_left)).toLinearMap
    (inclusion inf_le_left).injective
  apply finrank_eq_one_iff.mp
  change Module.finrank ℚ H=1
  have pos : 0<Module.finrank ℚ H := Module.finrank_pos
  have le : Module.finrank ℚ H≤2 := (finrank_le_of_le_right (show H≤K from inf_le_left)).trans two.le
  by_contra h
  have hd : Module.finrank ℚ H=2 := by omega
  by_cases small : n≤2
  · have d := finrank_dvd_of_le_right (show H≤J from inf_le_right)
    change _ ∣ Module.finrank ℚ (indicatorValueField ℂ n) at d
    rw [indicatorValueField_degree lo,hd] at d
    interval_cases n <;> revert d <;> decide
  have div := twice_real_degree_dvd_totient H (lt_of_not_ge small) (show H≤J from inf_le_right)
    (fun x hx => re x (into hx.1))
  rw [hd] at div
  have orders : n=5 ∨ n=8 ∨ n=10 := by
    interval_cases n <;> first | decide | exact False.elim (of_decide_eq_false (by decide) div)
  have val : n.totient=4 := by rcases orders with rfl|rfl|rfl <;> decide
  let b : ℕ := if n=8 then 2 else 5
  have bRange : b=2 ∨ b=5 := by dsimp [b]; split <;> simp
  have inJ : (Real.sqrt (b:ℝ):ℂ)∈J := by
    rcases orders with rfl|rfl|rfl
    · exact sqrt_five_mem_indicator
    · exact sqrt_two_mem_indicator
    · exact indicatorValueField_le_of_dvd (by decide : 5∣10) sqrt_five_mem_indicator
  let S := H ⊔ ℚ⟮(Real.sqrt (b:ℝ):ℂ)⟯
  have sJ : S≤J := sup_le inf_le_right (adjoin_simple_le_iff.mpr inJ)
  have sR : S≤R := sup_le (le_trans inf_le_left into) (adjoin_simple_le_iff.mpr ⟨_,rfl⟩)
  have bound := Nat.le_of_dvd (Nat.totient_pos.mpr lo)
    (twice_real_degree_dvd_totient S (lt_of_not_ge small) sJ (fun x hx => re x (sR hx)))
  rw [val] at bound
  let : FiniteDimensional ℚ J := FiniteDimensional.of_finrank_pos (by
    change 0<Module.finrank ℚ (indicatorValueField ℂ n)
    rw [indicatorValueField_degree lo,val]; decide)
  let : FiniteDimensional ℚ S := Module.Finite.of_injective (inclusion sJ).toLinearMap (inclusion sJ).injective
  have same : H=S := eq_of_le_of_finrank_le le_sup_left (by omega)
  have mem : (Real.sqrt (b:ℝ):ℂ)∈S :=
    (show ℚ⟮(Real.sqrt (b:ℝ):ℂ)⟯≤S from le_sup_right) (mem_adjoin_simple_self ℚ _)
  rw [←same] at mem
  exact excludes b bRange mem.1

/-- At each order through eleven, the quadratic conjugation of the
noninvertible dimension extends to ℂ while fixing every indicator value. -/
theorem nearGroup_conjugation (k n : ℕ) (hn : 0<n) (hi : n≤11)
    {δ : ℂ} (sqδ : δ^2=(3*k:ℕ)*δ+3) :
    ∃ τ : ℂ ≃ₐ[ℚ] ℂ, τ δ=(3*k:ℕ)-δ ∧ ∀ x∈indicatorValueField ℂ n, τ x=x := by
  let Δ := (3*k)^2+12
  let z := (Real.sqrt (Δ:ℝ):ℂ)
  let K := ℚ⟮z⟯
  let J := indicatorValueField ℂ n
  obtain ⟨irr,deg⟩ := nearGroup_radical_degree k
  change Module.finrank ℚ K=2 at deg
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (deg ▸ by decide)
  let : Algebra.IsQuadraticExtension ℚ K := ⟨deg⟩
  let : FiniteDimensional ℚ J := FiniteDimensional.of_finrank_pos
    ((indicatorValueField_degree hn).symm ▸ Nat.totient_pos.mpr hn)
  have square : z^2=(Δ:ℂ) := by dsimp [z]; exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg Δ)
  have int : IsIntegral ℤ z := ⟨X^2-C (Δ:ℤ),monic_X_pow_sub_C _ (by decide : 2≠0),by
    simpa using sub_eq_zero.mpr square⟩
  obtain ⟨σ,move⟩ : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ z≠z := by
    by_contra! fixed
    obtain ⟨b,hb⟩ := integer_of_fixed_complex int fixed
    apply irr (b:ℚ)
    change ((b:ℚ):ℂ)=z
    simpa only [Rat.cast_intCast] using hb
  have flip : σ z = -z := (sq_eq_sq_iff_eq_or_eq_neg.mp (show (σ z)^2=z^2 by
    rw [←map_pow,square,map_natCast])).resolve_left move
  obtain ⟨τ,left,right⟩ := complex_automorphism_fixing_disjoint K J (nearGroup_indicator_disjoint k n hn hi) σ
  have flip' : τ z= -z := (left z (mem_adjoin_simple_self ℚ z)).trans flip
  have eq : (2*δ-(3*k:ℕ))^2=z^2 := by
    rw [square]
    push_cast [Δ] at sqδ ⊢
    linear_combination 4*sqδ
  refine ⟨τ,?_,right⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h <;>
    have mapped := congrArg τ h <;>
    simp only [map_sub,map_mul,map_natCast,map_ofNat,map_neg,flip',neg_neg] at mapped <;>
    push_cast at mapped h ⊢ <;> linear_combination (mapped+h)/2

end CatLib.RankFour
