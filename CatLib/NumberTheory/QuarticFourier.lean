/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:42:21 +08:00
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic
public import Mathlib.GroupTheory.SpecificGroups.KleinFour

/-! # The three even Dirichlet characters of a real quartic Galois quotient -/

@[expose] public section
noncomputable section
namespace CatLib.QuarticFourier
open scoped Classical ComplexConjugate
open Complex

/-- The squared absolute values of the three nontrivial Fourier
coefficients of a real function on the Klein group or on the cyclic group
of order four. In the cyclic case the two faithful characters are conjugate. -/
def fourierSquares (cyclic : Bool) (q : Fin 4 → ℝ) : Fin 3 → ℝ :=
  let a := q 0; let b := q 1; let c := q 2; let d := q 3
  if cyclic then ![(a-b+c-d)^2,(a-c)^2+(b-d)^2,(a-c)^2+(b-d)^2]
  else ![(a-b+c-d)^2,(a+b-c-d)^2,(a-b-c+d)^2]

/-- Unnormalized Parseval in either quartic abelian Galois group. -/
theorem quartic_parseval (cyclic : Bool) (q : Fin 4 → ℝ) :
    4*∑ i,(q i)^2=(∑ i,q i)^2+∑ j,fourierSquares cyclic q j := by
  cases cyclic <;> simp [fourierSquares,Fin.sum_univ_four,Fin.sum_univ_three] <;> ring

/-- The multiplication table on four labels, cyclic when the flag is true and Klein otherwise. -/
def quarticMul (cyclic : Bool) (i j : Fin 4) : Fin 4 :=
  if cyclic then i+j else
    ![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]] i j

private def cyclicLabel : Fin 4 ≃ Multiplicative (ZMod 4) := Equiv.refl _

private def kleinLabel : Fin 4 ≃ Multiplicative (ZMod 2 × ZMod 2) where
  toFun := ![(0,0),(1,0),(0,1),(1,1)]
  invFun x := if x.toAdd.1=0 then if x.toAdd.2=0 then 0 else 2
    else if x.toAdd.2=0 then 1 else 3
  left_inv := by decide
  right_inv := by decide

/-- Every group of order four admits a numbering by one of the two quartic tables,
with the identity at label zero. -/
theorem numbered_group {H : Type*} [Group H] (size : Nat.card H=4) :
    ∃ (cyclic : Bool) (e : Fin 4 ≃ H), e 0=1 ∧ ∀ i j,e (quarticMul cyclic i j)=e i*e j := by
  classical
  by_cases cyclic : IsCyclic H
  · have model := zmodCyclicMulEquiv cyclic
    rw [size] at model
    exact ⟨true,cyclicLabel.trans model.toEquiv,model.map_one,fun i j =>
      (congrArg model (show cyclicLabel (quarticMul true i j)=cyclicLabel i*cyclicLabel j by rfl)).trans
        (model.map_mul _ _)⟩
  · let : IsKleinFour H := ⟨size,(not_isCyclic_iff_exponent_eq_prime Nat.prime_two (by simpa using size)).mp cyclic⟩
    obtain ⟨model⟩ := IsKleinFour.nonempty_mulEquiv (G₁:=Multiplicative (ZMod 2 × ZMod 2)) (G₂:=H)
    have law : ∀ i j,kleinLabel (quarticMul false i j)=kleinLabel i*kleinLabel j := by decide
    exact ⟨false,kleinLabel.trans model.toEquiv,model.map_one,
      fun i j => (congrArg model (law i j)).trans (model.map_mul _ _)⟩

private def coefficient (cyclic : Bool) (j : Fin 3) : Fin 4 → ℂ :=
  if cyclic then ![![1,-1,1,-1],![1,I,-1,-I],![1,-I,-1,I]] j
  else ![![1,-1,1,-1],![1,1,-1,-1],![1,-1,-1,1]] j

private theorem coefficient_mul (b : Bool) (r : Fin 3) (i j : Fin 4) :
    coefficient b r (quarticMul b i j)=coefficient b r i * coefficient b r j := by
  cases b <;> fin_cases r <;> fin_cases i <;> fin_cases j <;>
    norm_num [coefficient,quarticMul,Complex.I_mul_I]

private theorem fourier_norm_sq (b : Bool) (j : Fin 3) (q : Fin 4 → ℝ) :
    fourierSquares b q j=‖∑ i, coefficient b j i * (q i:ℂ)‖^2 := by
  cases b <;> fin_cases j <;>
    simp [fourierSquares,coefficient,Fin.sum_univ_four,Complex.sq_norm,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring

private def numberedWeight {H : Type*} [Group H] (b : Bool) (e : Fin 4 ≃ H)
    (one : e 0 = 1) (law : ∀ i j, e (quarticMul b i j) = e i * e j) (j : Fin 3) :
    H →* ℂ where
  toFun g := coefficient b j (e.symm g)
  map_one' := by rw [← one,e.symm_apply_apply]; cases b <;> fin_cases j <;> rfl
  map_mul' g h := by
    obtain ⟨i,rfl⟩ := e.surjective g
    obtain ⟨l,rfl⟩ := e.surjective h
    rw [← law]; simp only [e.symm_apply_apply]; exact coefficient_mul b j i l

private theorem numberedWeight_apply {H : Type*} [Group H] (b : Bool) (e : Fin 4 ≃ H)
    (one : e 0 = 1) (law : ∀ i j, e (quarticMul b i j) = e i * e j) (j : Fin 3) (i : Fin 4) :
    numberedWeight b e one law j (e i) = coefficient b j i := by
  simp only [numberedWeight,MonoidHom.coe_mk,OneHom.coe_mk,e.symm_apply_apply]

/-- The faithful mode for a *specified* cyclic ordering, with no choice of a
Galois generator hidden in the enumeration of the quotient. -/
theorem cyclic_mode {H : Type*} [Group H] (e : Fin 4 ≃ H)
    (law : ∀ i j, e (i+j) = e i * e j) :
    ∃ η : H →* ℂˣ, (η (e 1) : ℂ) = I ∧ ∀ q : Fin 4 → ℂ,
      (∀ i, conj (q i) = q i) → ‖∑ i, (η (e i) : ℂ) * q i‖ ^ 2 =
        ((q 0).re - (q 2).re)^2 + ((q 1).re - (q 3).re)^2 := by
  have one : e 0 = 1 := mul_right_cancel (show e 0 * e 0 = 1 * e 0 by
    rw [← law,zero_add,one_mul])
  let w := numberedWeight true e one law 1
  refine ⟨w.toHomUnits,?_,fun q real => ?_⟩
  · rw [MonoidHom.coe_toHomUnits,show w (e 1) = _ from numberedWeight_apply true e one law 1 1]
    rfl
  · have re (i) : ((q i).re : ℂ) = q i := Complex.conj_eq_iff_re.mp (real i)
    have h := fourier_norm_sq true 1 (fun i => (q i).re)
    simp only [re] at h
    have atLabel (i : Fin 4) : w (e i) = coefficient true 1 i :=
      numberedWeight_apply true e one law 1 i
    simp only [MonoidHom.coe_toHomUnits,atLabel]
    exact h.symm

/-- A numbering of a quartic group and its character table, pulled back to the
cyclotomic units. The inverse in the pullback accounts for the permutation of
basis vectors in the diagonal action. -/
structure QuotientFourierCharacters {N : ℕ} {H : Type*} [Group H] [Fintype H]
    (φ : (ZMod N)ˣ →* H) where
  cyclic : Bool
  label : Fin 4 ≃ H
  zero : label 0=1
  weight : Fin 3 → H →* ℂ
  character : Fin 3 → DirichletCharacter ℂ N
  unit : ∀ j g, ‖weight j g‖=1
  transform : ∀ j (u : (ZMod N)ˣ) g, weight j g = character j u * weight j (φ u*g)
  even : ∀ j,(character j).Even
  nontrivial : ∀ j, ∃ u,(character j).toUnitHom u ≠ 1
  faithful : cyclic=true → ∀ j : Fin 3,j≠0 →
    (∀ u,((character j).toUnitHom u)^4=1) ∧ ∃ u,((character j).toUnitHom u)^2≠1
  fourier : ∀ (q : H → ℝ) j,
    fourierSquares cyclic (q ∘ label) j=‖∑ g,weight j g * (q g:ℂ)‖^2

/-- A quotient of the cyclotomic units of order four on which complex
conjugation acts trivially supplies all three characters required in §3.5.
The signed Fourier sums are exactly the explicit cyclic or Klein squares. -/
theorem quartic_quotient_characters {N : ℕ} {H : Type*} [Group H] [Fintype H]
    (φ : (ZMod N)ˣ →* H) (surj : Function.Surjective φ) (real : φ (-1)=1)
    (size : Nat.card H=4) : Nonempty (QuotientFourierCharacters φ) := by
  classical
  obtain ⟨b,e,one,law⟩ := numbered_group size
  let W := numberedWeight b e one law
  let χ (j : Fin 3) : DirichletCharacter ℂ N :=
    MulChar.ofUnitHom (((W j).toHomUnits.comp φ)⁻¹)
  have val (j : Fin 3) (u : (ZMod N)ˣ) : χ j u=(W j (φ u))⁻¹ := by
    rw [show χ j u=_ from MulChar.ofUnitHom_coe _ u]
    change (↑(((W j).toHomUnits (φ u))⁻¹):ℂ)=_
    rw [Units.val_inv_eq_inv_val,MonoidHom.coe_toHomUnits]
  have atLabel j i : W j (e i) = coefficient b j i := by
    exact numberedWeight_apply b e one law j i
  refine ⟨⟨b,e,one,W,χ,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j g
    obtain ⟨i,rfl⟩ := e.surjective g
    rw [atLabel]
    cases b <;> fin_cases j <;> fin_cases i <;> simp [coefficient]
  · intro j u g
    rw [val,map_mul,←mul_assoc,inv_mul_cancel₀ (isUnit_iff_ne_zero.mp ((Group.isUnit (φ u)).map (W j))),one_mul]
  · intro j
    change χ j ((-1:(ZMod N)ˣ):ZMod N)=1
    rw [val,real,map_one,inv_one]
  · intro j
    have moves : ∃ i,coefficient b j i≠1 := by
      use (if b then ![1,2,2] j else ![1,2,1] j)
      cases b <;> fin_cases j <;> norm_num [coefficient]
    obtain ⟨i,hi⟩ := moves
    obtain ⟨u,hu⟩ := surj (e i)
    refine ⟨u,fun eq => hi ?_⟩
    have h := congrArg Units.val eq
    rw [MulChar.coe_toUnitHom,val,hu,atLabel] at h
    exact inv_eq_one.mp h
  · rintro rfl j hj
    constructor
    · intro u
      apply Units.ext
      rw [Units.val_pow_eq_pow_val,MulChar.coe_toUnitHom,val,inv_pow]
      obtain ⟨i,hi⟩ := e.surjective (φ u)
      rw [←hi,atLabel]; fin_cases j <;> fin_cases i <;> norm_num [coefficient,show (-I)^4=1 by rw [Even.neg_pow (by decide : Even 4), Complex.I_pow_four],Complex.I_pow_four]
    · obtain ⟨u,hu⟩ := surj (e 1)
      refine ⟨u,fun h => ?_⟩
      have hh := congrArg Units.val h
      rw [Units.val_pow_eq_pow_val,MulChar.coe_toUnitHom,val,hu,atLabel,inv_pow] at hh
      fin_cases j <;> first | exact hj rfl | norm_num [coefficient,Complex.I_sq] at hh
  · intro q j
    rw [fourier_norm_sq,←Equiv.sum_comp e (fun g => W j g * (q g:ℂ))]
    simp only [atLabel,Function.comp_apply]

end CatLib.QuarticFourier
