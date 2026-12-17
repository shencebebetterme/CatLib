/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:09:42 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.SphericalArithmetic

/-! # A scalar third-indicator bound on every conjugate of the spherical dimension -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory FusionCenter CharacterProjector
open CatLib.SelfDualSphericalization CatLib.CasimirSignBlocks Polynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

/-- Squared norm of the vector of coefficients in the third-moment bound. -/
def Parameters.thirdWeightNorm (P : Parameters) : ℤ :=
  100+(8+2*P.a)^2+(8+2*P.g)^2+(8+2*P.j)^2

/-- The quantities from the real third-moment bound obey a quadratic
inequality independent of the signs of the chosen dimension character. -/
theorem spherical_third_moment_bound {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (p : PivotalStructure C) (hs : p.IsSpherical) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    let P := Parameters.read (ordinaryTensor e)
    let G := ∑ i : SimpleClass C,pivotalDimension ℂ p i.rep^2
    let w := (reciprocalSquareMoment (tensorCasimirPolynomial P.tensor)).re
    ∃ H : ℝ,(36*w-10)*(σ G).re-16≤H ∧ H^2≤P.thirdWeightNorm*(σ G).re := by
  intro P G w
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let d (i : Fin 4) := (σ (pivotalDimension ℂ p (e i).rep)).re
  obtain ⟨R⟩ := spherical_conjugate_frame sd e hu p hs σ
  change P.RealCharacterFrame d at R
  have val i : (d i:ℂ)=σ (pivotalDimension ℂ p (e i).rep) :=
    Complex.conj_eq_iff_re.mp (sphericalDimension_galois_real p hs σ _)
  have Gd : σ G=(R.degree 0:ℂ) := by
    rw [show G=∑ i,pivotalDimension ℂ p (e i).rep^2 from (e.sum_comp _).symm,
      Parameters.RealCharacterFrame.degree,R.first]
    simp only [map_sum,map_pow,Complex.ofReal_sum,Complex.ofReal_pow,val]
  have W : w=∑ a,(R.degree a)⁻¹^2 := by
    dsimp only [w]
    rw [R.casimir_polynomial,reciprocalSquareMoment_roots _ (fun a => by exact_mod_cast (R.degree_pos a).ne')]
    simp only [←Complex.ofReal_inv,←Complex.ofReal_pow,Complex.re_sum,Complex.ofReal_re]
  obtain ⟨χ,inj,cd⟩ := real_frame_ring_characters sd e hu σ R
  have atom := codegree_atom_mass p hs sd σ χ inj
  simp only [map_pow,map_inv₀,cd,←Complex.ofReal_inv,←Complex.ofReal_pow,Complex.ofReal_re,←W] at atom
  have third := (spherical_short_indicator_bounds p hs σ).2
  let N (i : Fin 4) : ℕ := categoryTable ℂ e i i i
  let c (i : Fin 4) : ℝ := 8+2*N i
  let H := ∑ i,c i*|d i|
  have norm i : ‖σ (pivotalDimension ℂ p (e i).rep)‖=|d i| := by rw [←val,Complex.norm_real,Real.norm_eq_abs]
  have S : (∑ i : SimpleClass C,‖σ (pivotalDimension ℂ p i.rep)‖)=∑ i,|d i| := by
    rw [←e.sum_comp];simp only [norm]
  have A : (∑ i : SimpleClass C,‖σ (pivotalDimension ℂ p i.rep)‖ *
      Module.finrank ℂ (𝟙_ C ⟶ tensorPowerObject (i.repᘁ : C) 3)) =∑ i,|d i| *(N i:ℝ) := by
    rw [←e.sum_comp];simp only [norm,finrank_selfDual_triple sd,N,categoryTable]
  have Hval : H=8*(∑ i,|d i|)+2*(∑ i,|d i| *(N i:ℝ)) := by
    simp only [H,c,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have T : (∑ i,c i^2)=(P.thirdWeightNorm:ℝ) := by
    have read := read_ordinaryTensor sd e hu
    have valT (i : Fin 4) : (N i:ℤ)=P.tensor i i i := by rw [show P.tensor=ordinaryTensor e from read];rfl
    simp only [Fin.sum_univ_four,c,Parameters.thirdWeightNorm,Int.cast_add,Int.cast_pow,Int.cast_mul,
      Int.cast_ofNat]
    simp_rw [← Int.cast_natCast (R:=ℝ),valT]
    norm_num [Parameters.tensor,selfDualTable,Matrix.cons_val]
  have D : (∑ i,|d i| ^2)=R.degree 0 := by simp [Parameters.RealCharacterFrame.degree,R.first]
  refine ⟨H,?_,?_⟩
  · change 36*(σ G).re*_≤10*(σ G).re+16+8*(∑ i : SimpleClass C,_) +2*(∑ i : SimpleClass C,_) at third
    rw [Gd,Complex.ofReal_re,S,A] at third
    rw [Gd,Complex.ofReal_re,Hval]
    nlinarith only [third,mul_le_mul_of_nonneg_left atom (R.degree_pos 0).le]
  · have bound := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun i => |d i|)
    rwa [T,D,←Complex.ofReal_re (R.degree 0),←Gd] at bound

/-- A lower bound on a conjugate contradicts the third moment whenever
the rational squared gap at that lower bound is already positive. -/
theorem third_moment_contradiction {q T L D H : ℝ} (lp : 0<L) (ld : L≤D)
    (small : q*D-16≤H) (square : H^2≤T*D)
    (sign : 0<q*L-16) (gap : T*L<(q*L-16)^2) : False := by
  have dp := lp.trans_le ld
  have hq : 0<q := by by_contra! hn;linarith only [mul_nonpos_of_nonpos_of_nonneg hn lp.le,sign]
  have pos : 0<q*D-16 := by linarith only [mul_le_mul_of_nonneg_left ld hq.le,sign]
  have upper := (sq_le_sq₀ pos.le (pos.le.trans small)).mpr small
  have upper' : L*(q*D-16)^2 ≤ L*(T*D) := mul_le_mul_of_nonneg_left (upper.trans square) lp.le
  have lower := mul_lt_mul_of_pos_left gap dp
  have prod : 0≤(D-L)*((q*D)*(q*L)-256) := by
    have a : 16≤q*D := by linarith only [pos]
    have b : 16≤q*L := by linarith only [sign]
    have h := mul_le_mul a b (by norm_num : (0:ℝ)≤16) (by linarith only [a])
    exact mul_nonneg (sub_nonneg.mpr ld) (by linarith only [h])
  nlinarith only [upper',lower,prod]

end CatLib.RankFour
