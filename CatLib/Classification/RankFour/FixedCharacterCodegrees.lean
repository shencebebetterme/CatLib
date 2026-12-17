/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:52:28 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.FixedQuotientCategory
public import CatLib.Classification.RankThree.Quadratic.QuadraticEmbeddings

/-! # The integral character and its formal codegree in each fixed-action table -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory SelfDualSphericalization FusionCenter IntermediateField Polynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace FixedQuotient

theorem Character.map {P : FixedQuotient} {x y : ℂ} (u : P.Character x y) (τ : ℂ ≃+* ℂ) :
    P.Character (τ x) (τ y) := ⟨by simpa [map_ofNat] using congrArg τ u.xx,by simpa using congrArg τ u.xy,
      by simpa [map_ofNat] using congrArg τ u.yy⟩

/-- Each coordinate satisfies its monic cubic multiplication polynomial. -/
theorem x_integral {P : FixedQuotient} {x y : ℂ} (u : P.Character x y) : IsIntegral ℤ x := by
  let f : ℤ[X] := X^3+(-C (P.a+P.c)*X^2+C (P.a*P.c-P.b^2-2)*X+C (2*P.c))
  refine ⟨f,?_,?_⟩
  · apply monic_X_pow_add; compute_degree
    all_goals norm_num
  · change aeval x f = 0
    simp [f,map_ofNat]
    linear_combination (x-P.c)*u.xx+P.b*u.xy

/-- For a conjugate pair of distinct dimensions in a quadratic field, the
remaining character is integral and its reciprocal codegree is the residual mass. -/
theorem quadratic_partner {P : FixedQuotient} {x y : ℂ} (u : P.Character x y)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (τ : ℂ ≃+* ℂ)
    (pair : ∀ z : K, ((Algebra.trace ℚ K z : ℚ) : ℂ) = (z:ℂ)+τ z ∧
      ((Algebra.norm ℚ z : ℚ) : ℂ) = (z:ℂ)*τ z)
    (hx : x ∈ K) (hy : y ∈ K) (moved : x ≠ τ x ∨ y ≠ τ y)
    (nonzero : 2+x^2+y^2 ≠ 0) :
    ∃ r s : ℤ, P.Character (r:ℂ) (s:ℂ) ∧ 3 ≤ 2+r^2+s^2 ∧
      1/(2+x^2+y^2)+1/(2+(τ x)^2+(τ y)^2) = 1/2-1/((2+r^2+s^2:ℤ):ℂ) := by
  obtain ⟨tx,_,xt,_⟩ := RankThree.quadratic_trace_norm_integers K pair hx (x_integral u)
  obtain ⟨ty,_,yt,_⟩ := RankThree.quadratic_trace_norm_integers K pair hy (x_integral (u.swap P))
  obtain ⟨r,s,h⟩ := P.integer_character u (u.map τ) moved xt yt
  have above : 3 ≤ 2+r^2+s^2 := by
    by_contra! lt
    have r0 : r=0 := by nlinarith [sq_nonneg r,sq_nonneg s]
    have s0 : s=0 := by nlinarith [sq_nonneg s,sq_nonneg r]
    have sq := h.xx
    simp [r0,s0] at sq
  have distinct : x ≠ r ∨ y ≠ s := by
    by_contra! eq
    obtain ⟨rfl',rfl''⟩ := eq
    simp [rfl',rfl''] at moved
  have distinct' : τ x ≠ r ∨ τ y ≠ s := by
    by_contra! eq
    exact distinct.elim (fun h => h (τ.injective (eq.1.trans (map_intCast τ r).symm)))
      (fun h => h (τ.injective (eq.2.trans (map_intCast τ s).symm)))
  have nz : 2+(τ x)^2+(τ y)^2 ≠ 0 := by simpa [map_ofNat] using (_root_.map_ne_zero τ).mpr nonzero
  have hr : 2+(r:ℂ)^2+(s:ℂ)^2 ≠ 0 := by exact_mod_cast (show 2+r^2+s^2 ≠ 0 by omega)
  refine ⟨r,s,h,above,?_⟩
  push_cast
  exact P.reciprocal u (u.map τ) h moved distinct distinct' nonzero nz hr

end FixedQuotient

open scoped CatLib.SelfDualSphericalization.Cover
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The central projector implies integrality of the ratio to the codegree
of every rational fixed-action character, signed or ordinary. -/
theorem fixed_rational_codegree_quotient (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (odd : Bool) {P : FixedQuotient} {s r t : ℤ}
    (sign : s=1 ∨ s= -1) (tab : (if odd then signedTensor sd e else ordinaryTensor e) = P.tensor s)
    (char : P.Character (r:ℂ) (t:ℂ)) :
    IsIntegral ℤ (signedSquaredDimension sd / ((2+r^2+t^2:ℤ):ℂ)) := by
  let v : Fin 4 → ℂ := ![1,(s:ℂ),(r:ℂ),(t:ℂ)]
  let w (i : SimpleClass C) := v (e.symm i)
  have unit : w (fusionUnitClass ℂ) = 1 := by simp [w,v,← hu]
  have coeff (i j l : Fin 4) : ((P.tensor s i j l):ℂ) =
      (signMultiplicity sd false (e i) (e j) (e l):ℂ) +
        (if odd then -1 else 1)*signMultiplicity sd true (e i) (e j) (e l) := by
    rw [← tab]
    cases odd
    · change ((fusionMultiplicity ℂ (e i).rep (e j).rep (e l).rep:ℤ):ℂ) = _
      rw [← signMultiplicity_add sd]; push_cast; simp
    · change ((signedCoefficient sd (e i) (e j) (e l)):ℂ) = _
      simp [signedCoefficient,sub_eq_add_neg]
  have prod (i j : SimpleClass C) : w i*w j = ∑ l,
      ((signMultiplicity sd false i j l:ℂ)+(if odd then -1 else 1)*signMultiplicity sd true i j l)*w l := by
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [← e.sum_comp]; simpa [w,v,coeff] using char.tensor_product P sign i j
  obtain ⟨χ,eval⟩ := exists_cover_character sd odd w unit prod
  let : Finite (SimpleClass (Cover sd)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover sd))
  let H := 2+r^2+t^2
  have nz : (H:ℂ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by dsimp [H]; positivity)
  have cg : CharacterProjector.codegree χ = 2*(H:ℂ) := by
    rw [CharacterProjector.codegree,← (simpleClasses sd).sum_comp,Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [eval]
    rw [← e.sum_comp,← e.sum_comp (fun i => ((if odd && false then -1 else 1)*w i)^2)]
    cases odd <;> rcases sign with rfl|rfl <;> norm_num [w,v,H,Fin.sum_univ_four,Matrix.cons_val] <;> ring
  obtain ⟨Y,hY⟩ := signed_codegree_quotient_dimension sd χ nz cg
  change IsIntegral ℤ (signedSquaredDimension sd/(H:ℂ))
  rw [hY]
  exact pivotalDimension_isIntegral ℂ _ _

end CatLib.RankFour
