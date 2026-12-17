/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:58:30 +08:00
-/
module

public import CatLib.Classification.RankFour.FixedThreeTrace
public import CatLib.Classification.RankFour.FixedCharacterCodegrees

/-! # Combining the two conjugate pairs and the integral projector quotients -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open IntermediateField
set_option backward.isDefEq.respectTransparency false

/-- A pair of quadratic character rows in a fixed-action presentation, with
its real codegrees identified in the two embeddings. -/
structure FixedQuadraticRow (P : FixedQuotient) (K : IntermediateField ℚ ℂ) (τ : ℂ ≃+* ℂ)
    (E e : ℝ) where
  x : ℂ
  y : ℂ
  character : P.Character x y
  x_mem : x ∈ K
  y_mem : y ∈ K
  moved : x ≠ τ x ∨ y ≠ τ y
  mass : 2+x^2+y^2=(E:ℂ)
  conjugate : 2+(τ x)^2+(τ y)^2=(e:ℂ)

theorem FixedQuadraticRow.partner {P : FixedQuotient} {K : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ K] {τ : ℂ ≃+* ℂ} {E e : ℝ} (h : FixedQuadraticRow P K τ E e)
    (pair : ∀ z : K, ((Algebra.trace ℚ K z:ℚ):ℂ)=(z:ℂ)+τ z ∧ ((Algebra.norm ℚ z:ℚ):ℂ)=(z:ℂ)*τ z)
    (pos : 0<E) : ∃ r s : ℤ, P.Character (r:ℂ) (s:ℂ) ∧
      3≤2+r^2+s^2 ∧ 1/E+1/e=1/2-1/((2+r^2+s^2:ℤ):ℝ) := by
  have nz : 2+h.x^2+h.y^2 ≠ 0 := h.mass ▸ (by exact_mod_cast pos.ne')
  obtain ⟨r,s,char,sz,rec⟩ := P.quadratic_partner h.character K τ pair h.x_mem h.y_mem h.moved nz
  rw [h.mass,h.conjugate] at rec
  refine ⟨r,s,char,sz,Complex.ofReal_injective ?_⟩
  push_cast
  simpa only [Int.cast_add,Int.cast_pow,Int.cast_ofNat] using rec

/-- Given the conjugate rows from the two actual tables, their integral
projector quotients and the quadratic ENO norm and trace force `D < 1000`. -/
theorem fixed_quadratic_bound_of_rows {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {τ : ℂ ≃+* ℂ}
    (pair : ∀ z : K, ((Algebra.trace ℚ K z:ℚ):ℂ)=(z:ℂ)+τ z ∧ ((Algebra.norm ℚ z:ℚ):ℂ)=(z:ℂ)*τ z)
    {D d E e : ℝ} {S O : FixedQuotient} (s : FixedQuadraticRow S K τ E e) (o : FixedQuadraticRow O K τ D d)
    (sq : ∀ r t : ℤ, S.Character (r:ℂ) (t:ℂ) → IsIntegral ℤ ((E:ℂ)/((2+r^2+t^2:ℤ):ℂ)))
    (oq : ∀ r t : ℤ, O.Character (r:ℂ) (t:ℂ) → IsIntegral ℤ ((E:ℂ)/((2+r^2+t^2:ℤ):ℂ)))
    (ep : 0<e) (dp : 0<d) (ord : e≤E) (strict : E<D) {k : ℕ} (kp : 0<k)
    (kn : E*e=k*(D*d)) {t : ℤ} (tr : E/D+e/d=t) : D<1000 := by
  have Ep := ep.trans_le ord
  have Dp := Ep.trans strict
  obtain ⟨r,v,χ,sz,rec⟩ := s.partner pair Ep
  obtain ⟨R,V,ψ,Sz,Rec⟩ := o.partner pair Dp
  let h : ℤ := 2+r^2+v^2
  let H : ℤ := 2+R^2+V^2
  have hp : 0<h := by omega
  have Hp : 0<H := by omega
  have em : (E:ℂ) ∈ K := s.mass ▸ K.add_mem (K.add_mem (K.natCast_mem 2) (K.pow_mem s.x_mem 2)) (K.pow_mem s.y_mem 2)
  have ce : τ (E:ℂ)=(e:ℂ) := by rw [← s.mass];simpa [map_ofNat] using s.conjugate
  have proj (m : ℤ) (mp : 0<m) (hi : IsIntegral ℤ ((E:ℂ)/m)) :
      (∃ l : ℤ, E+e=(l:ℝ)*m) ∧ ∃ n : ℤ, E*e=(m:ℝ)^2*n := by
    obtain ⟨z,n,zz,nn⟩ := RankThree.quadratic_trace_norm_integers K pair (K.div_mem em (K.intCast_mem m)) hi
    rw [map_div₀,ce,map_intCast] at zz nn
    have tr' : (z:ℝ)=E/m+e/m := by exact_mod_cast zz
    have nr : (n:ℝ)=(E/m)*(e/m) := by exact_mod_cast nn
    have nz : (m:ℝ)≠0 := by exact_mod_cast mp.ne'
    field_simp [nz] at tr' nr
    exact ⟨⟨z,by linarith only [tr']⟩,n,by linear_combination -nr⟩
  obtain ⟨_,n,hh⟩ := proj H Hp (oq R V ψ)
  have np : 0<n := by
    by_contra! le
    have nonpos := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (H:ℝ)) (show (n:ℝ)≤0 by exact_mod_cast le)
    linarith only [hh,nonpos,mul_pos Ep ep]
  have nb : (H:ℝ)^2 ≤ E*e := hh ▸ le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast np)
  have cases := fixed_quadratic_short_codegree dp ep ord strict kp kn tr sz Sz rfl rec Rec nb
  have left : s.x≠r ∨ s.y≠v := by
    by_contra! eq
    have move := s.moved
    simp [eq.1,eq.2] at move
  have right : τ s.x≠r ∨ τ s.y≠v := by
    by_contra! eq
    exact left.elim (fun h => h (τ.injective (eq.1.trans (map_intCast τ r).symm)))
      (fun h => h (τ.injective (eq.2.trans (map_intCast τ v).symm)))
  obtain ⟨⟨j,sum⟩,m,norm⟩ := proj h hp (sq r v χ)
  rcases cases with three|four
  · obtain ⟨a,sumA,normA⟩ := FixedQuotient.codegree_three_trace_norm s.character (s.character.map τ)
      χ s.moved left right three
    change 2+r^2+v^2=3 at three
    rw [show h=3 from three] at sum
    rw [s.mass,s.conjugate] at sumA normA
    have add : E+e=(a:ℝ)^2+24 := by exact_mod_cast sumA
    have mul : E*e=6*((a:ℝ)^2+24) := by exact_mod_cast normA
    have eq : a^2+24=j*3 := by exact_mod_cast (add.symm.trans sum)
    have dvd : 3 ∣ a^2 := by omega
    rw [pow_two] at dvd
    exact fixed_three_bound dp ep ord strict kp kn tr Hp Rec add mul ((Int.prime_three.2.2 a a dvd).elim id id)
  · have normC : (E:ℂ)*(e:ℂ)=16*(m:ℂ) := by
      change 2+r^2+v^2=4 at four
      rw [show h=4 from four] at norm
      exact_mod_cast (by norm_num at norm; exact norm : E*e=16*(m:ℝ))
    rw [←s.mass,←s.conjugate] at normC
    exact False.elim (FixedQuotient.codegree_four_impossible s.character (s.character.map τ) χ s.moved left right four normC)

end CatLib.RankFour
