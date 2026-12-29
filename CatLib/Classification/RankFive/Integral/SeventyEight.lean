/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:17:43 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.LargeSimple
public import CatLib.FusionCategory.Dimension.RowCentralizer

/-! # Symmetry in the dimension-78 branch

A non-Perron Hopf-link row at a six-dimensional simple would take a
value `v` satisfying `v² + v = 3` at the other such simple. Balancing
makes `v / 3` an algebraic integer, which contradicts its trace. The
Perron row centralizes every simple and its square contains them all.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Integral
open CategoryTheory MonoidalCategory FusionCenter GrothendieckRing
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 640000

private theorem not_integral_third {z : ℂ} (hz : IsIntegral ℤ z) (eq : 3*z^2 + z = 1) : False := by
  have fixed (σ : ℂ ≃ₐ[ℚ] ℂ) : σ z = z := by
    by_contra ne
    have e := congrArg σ eq
    simp only [map_add,map_mul,map_ofNat,map_pow,map_one] at e
    have a : (σ z - z) * (3*(z + σ z)+1) = 0 := by linear_combination e - eq
    have b := (mul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr ne)
    have int : IsIntegral ℤ (σ z) := hz.map (σ.restrictScalars ℤ).toAlgHom
    have invariant (τ : ℂ ≃ₐ[ℚ] ℂ) : τ (z + σ z) = z + σ z := by
      have t := congrArg τ b
      simp only [map_mul,map_ofNat,map_one,map_zero,
        show τ (3 * (z + σ z) + 1) = τ (3 * (z + σ z)) + τ 1 from map_add _ _ _] at t
      linear_combination (t - b) / 3
    obtain ⟨m,h⟩ := integer_of_fixed_complex (hz.add int) invariant
    rw [← h] at b
    have : 3*m+1 = (0:ℤ) := by exact_mod_cast b
    omega
  obtain ⟨m,rfl⟩ := integer_of_fixed_complex hz fixed
  have : 3*m^2+m = 1 := by exact_mod_cast eq
  by_cases h : m = 0
  · subst m; contradiction
  have bound : 1 ≤ m^2 := by nlinarith
  nlinarith

private theorem solve_link {x y u v : ℂ} (nonzero : ‖y‖ = 2) (xy : x*y = y)
    (yy : y*y = 1 + x + y) (uu : u*u = 1 + x + 2*y + 2*u + 3*v)
    (vv : v*v = 1 + x + 2*y + 3*u + 2*v) (uv : u*v = 3*u + 3*v)
    (div : ∃ z : ℂ, IsIntegral ℤ z ∧ v = 3*z) :
    x = 1 ∧ y = 2 ∧ u = 6 ∧ v = 6 := by
  have hy : y ≠ 0 := by intro h; rw [h,norm_zero] at nonzero; norm_num at nonzero
  have hx : x = 1 := mul_right_cancel₀ hy (xy.trans (one_mul _).symm)
  subst x
  have y2 : y = 2 := by
    have f : (y-2)*(y+1) = 0 := by linear_combination yy
    apply sub_eq_zero.mp
    refine (mul_eq_zero.mp f).resolve_right ?_
    intro h
    rw [eq_neg_of_add_eq_zero_left h,norm_neg,norm_one] at nonzero
    norm_num at nonzero
  subst y
  have fact : (u-v)*(u+v+1) = 0 := by linear_combination uu - vv
  rcases mul_eq_zero.mp fact with g|g
  · have h := sub_eq_zero.mp g
    subst v
    have e : u = 6 := by linear_combination uu - uv
    exact ⟨rfl,rfl,e,e⟩
  · obtain ⟨z,integral,rfl⟩ := div
    exact False.elim (not_integral_third integral (by
      linear_combination ((3*z-3)*g - uv) / 3))

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
local notation "N" => Residual.dim78.record.rule

private theorem link_equations (z : Fin 5 → ℂ) (one : z 0 = 1)
    (mul : ∀ i j, z i*z j = ∑ k, (N i j k : ℂ)*z k)
    (norm : ‖z 2‖ = 2) (div : ∃ w : ℂ, IsIntegral ℤ w ∧ z 4 = 3*w) :
    z 1 = 1 ∧ z 2 = 2 ∧ z 3 = 6 ∧ z 4 = 6 := by
  have xy := mul 1 2
  have yy := mul 2 2
  have uu := mul 3 3
  have vv := mul 4 4
  have uv := mul 3 4
  rw [show N 1 2 = ![0,0,1,0,0] from funext (by decide +kernel)] at xy
  rw [show N 2 2 = ![1,1,1,0,0] from funext (by decide +kernel)] at yy
  rw [show N 3 3 = ![1,1,2,2,3] from funext (by decide +kernel)] at uu
  rw [show N 4 4 = ![1,1,2,3,2] from funext (by decide +kernel)] at vv
  rw [show N 3 4 = ![0,0,0,3,3] from funext (by decide +kernel)] at uv
  norm_num [Fin.sum_univ_succ,one,← add_assoc] at xy yy uu vv uv
  exact solve_link norm xy yy uu vv uv div

open ClosedSimpleClasses in
theorem Witness.symmetric_dim78 (w : Witness C .dim78) : ∀ X Y : C, Centralizes X Y := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨r,pos⟩ := pseudoUnitary_iff_positiveRibbon.mp
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral w.weak)
  let χ := hopfLinkCharacter r (w.e 3)
  let z (i) := χ (of (w.e i).rep)
  let t (i) := twistScalar ℂ r (w.e i)
  let d : Fin 5 → ℂ := ![1,1,2,6,6]
  have dim (i) : ribbonSimpleDimensionOver ℂ r (w.e i) = d i := by
    have h : fusionFPDim ℂ (w.e i).rep = ((![1,1,2,6,6] i : ℕ) : ℝ) := w.dims i
    rw [show ribbonSimpleDimensionOver ℂ r (w.e i) = _ from pos (w.e i),h]
    fin_cases i <;> norm_num [d]
  have trace (i) : ribbonTrace ℂ r (w.e i).rep (𝟙 _) = d i :=
    (ribbonTrace_id_eq_ribbonSimpleDimension r _).trans (dim i)
  have row (i) : r.sMatrix ℂ (w.e 3) (w.e i) = 6 * z i := by
    have h := hopfLinkCharacter_simple r (w.e 3) (w.e i)
    rw [trace] at h
    change z i = _ / 6 at h
    exact ((eq_div_iff (by norm_num : (6:ℂ) ≠ 0)).mp h).symm.trans (mul_comm _ _)
  have one : z 0 = 1 := by
    unfold z
    rw [w.unit,of_iso (fusionUnitClassRepIso ℂ),of_unit,map_one]
  have mul (i j) : z i*z j = ∑ k, (N i j k : ℂ)*z k := by
    unfold z
    rw [← map_mul,categoryTable_grothendieck_mul ℂ w.e,w.rule,map_sum]
    simp [zsmul_eq_mul]
  have bal (i) : t 3 * t i * (6 * z i) = ∑ k, (N 3 i k : ℂ) * t k * d k := by
    have h := sMatrix_balancing_sum r (w.e 3) (w.e i)
    rw [row,← w.e.sum_comp] at h
    have coeff (k) : fusionMultiplicity ℂ (w.e 3).rep (w.e i).rep (w.e k).rep = N 3 i k :=
      congrFun (congrFun (congrFun w.rule 3) i) k
    simp only [coeff,trace] at h
    exact h
  have tors (i) : IsOfFinOrder (t i) :=
    twistScalar_isOfFinOrder ℂ r (w.e i) (Vafa.simpleTwist_isOfFinOrder ℂ r (w.e i))
  have tn (i) : t i ≠ 0 := (tors i).isUnit.ne_zero
  have norm : ‖z 2‖ = 2 := by
    have h := bal 2
    rw [show N 3 2 = ![0,0,0,2,0] from funext (by decide +kernel)] at h
    norm_num [Fin.sum_univ_succ,d] at h
    have e : t 2 * z 2 = 2 := by
      apply mul_left_cancel₀ (tn 3)
      linear_combination h / 6
    have eq := congrArg norm e
    simpa only [norm_mul,show ‖t 2‖ = 1 from ribbonTwist_norm_one r _,one_mul,
      Complex.norm_ofNat] using eq
  have div : ∃ u : ℂ, IsIntegral ℤ u ∧ z 4 = 3*u := by
    have integral (i) : IsIntegral ℤ (t i)⁻¹ :=
      (IsPrimitiveRoot.orderOf (t i)).inv.isIntegral (orderOf_pos_iff.mpr (tors i))
    refine ⟨(t 3)⁻¹ + (t 4)⁻¹,(integral 3).add (integral 4),?_⟩
    have h := bal 4
    rw [show N 3 4 = ![0,0,0,3,3] from funext (by decide +kernel)] at h
    norm_num [Fin.sum_univ_succ,d] at h
    field_simp [tn]
    linear_combination h / 6
  obtain ⟨x,y,u,v⟩ := link_equations z one mul norm div
  have all (i) : z i = d i := by
    fin_cases i <;> first | exact one | exact x | exact y | exact u | exact v
  let S : ClosedSimpleClasses ℂ C := ⊤
  have core : S.centralizer.mem (w.e 3) := by
    apply (S.mem_centralizer_row_iff r (ribbonSimpleDimensionOver ℂ r) (z := w.e 3) ?_).mpr
    · exact fun _ _ => rfl
    · intro j
      obtain ⟨i,rfl⟩ := w.e.surjective j
      rw [row,all,dim,dim]
      rfl
  have big : (⊤ : ClosedSimpleClasses ℂ C) ≤ (⊤ : ClosedSimpleClasses ℂ C).centralizer := by
    intro j _
    obtain ⟨i,rfl⟩ := w.e.surjective j
    apply S.centralizer.mul _ _ _ core core
    change categoryTable ℂ w.e 3 3 i ≠ 0
    rw [w.rule]
    exact (by decide +kernel : ∀ i, N 3 3 i ≠ 0) i
  rw [← property_le_iff,centralizer,centralizerClasses_property,property_top] at big
  exact fun X Y => big X trivial Y trivial

end CatLib.RankFive.Integral
