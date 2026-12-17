/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:13:23 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.ChannelBasis
public import CatLib.Models.WZW.ExceptionalFour.Coordinates

/-! # Spectrum of the vector crossing in G₂ at level four

Balancing gives the square of each eigenvalue. The ribbon trace
selects the signs. This gives the skein identity and the invertibility
used by the Clifford relations.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalFour
open CategoryTheory MonoidalCategory Limits FusionCenter
open MonoidalLinear Frobenius.Alexander
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

private abbrev B := β_ V V
private def scaled := vector.twist • B.hom

private theorem scaled_sq {a : Label} (f : X a ⟶ V ⊗ V) :
    (f ≫ scaled) ≫ scaled = a.twist • f := by
  rw [← twist_naturality, R.tensor, θ vector]
  simp [MonoidalCategory.tensorHom_def,smul_whiskerRight,whiskerLeft_smul,scaled,B,doubleBraiding,
    Linear.smul_comp,Linear.comp_smul]

private def signed (b : Bool) (n : ℕ) : Coef :=
  if b then -Coef.root (n%24) else Coef.root (n%24)

private theorem line {a : Label} (p : Retract (X a) (V ⊗ V)) (h : Adj vector a)
    (n : ℕ) (sq : (q^(2*n))^2 = a.twist) :
    ∃ b, p.i ≫ scaled = (signed b n).val • p.i := by
  obtain ⟨t,e⟩ := span h (inc_ne p) (p.i ≫ scaled)
  have s := scaled_sq p.i
  rw [← e,Linear.smul_comp,← e,smul_smul,← pow_two] at s
  have ht := (smul_left_injective ℂ (inc_ne p) s).trans sq.symm
  rcases eq_or_eq_neg_of_sq_eq_sq t _ ht with rfl|rfl
  · exact ⟨false,by simp [signed,Coef.root_val,e]⟩
  · exact ⟨true,by simp [signed,Coef.root_val,e]⟩

private theorem contribution {a : Label} {p : Retract (X a) (V ⊗ V)} {t : ℂ}
    (e : p.i ≫ scaled = t • p.i) : tr (V ⊗ V) (proj p ≫ scaled) = t * dim a := by
  rw [proj,Category.assoc,e,Linear.comp_smul,map_smul,smul_eq_mul,← proj,tr_proj]

private theorem vector_phase : vector.twist = q^12 := by rw [twist_pow]; rfl

private def residual (a b c d : Bool) : Coef :=
  signed a 0 * Coef.mdim 0 + signed b 15 * Coef.mdim 1 +
  signed c 7 * Coef.mdim 2 + signed d 18 * Coef.mdim 5 -
  Coef.root 12 * Coef.mdim 1

private theorem signs (a b c d : Bool)
    (h : (signed a 0).val * dim empty + (signed b 15).val * dim vector +
      (signed c 7).val * dim symmetric + (signed d 18).val * dim adjoint =
      vector.twist^2 * dim vector) :
    a = false ∧ b = false ∧ c = false ∧ d = false := by
  have check : ∀ a b c d : Bool, ¬ (a = false ∧ b = false ∧ c = false ∧ d = false) →
      (residual a b c d).unit = true := by decide +kernel
  by_contra e
  apply Coef.ne (check a b c d e)
  have w : (Coef.root 12).val = vector.twist^2 := by
    rw [vector_phase,← pow_mul]
    exact Coef.root_val 12
  simp only [residual,Coef.sub,Coef.add,Coef.mul,Coef.mdim_val,w]
  exact sub_eq_zero.mpr h

private theorem scaled_spectrum :
    vacuum.i ≫ scaled = q^0 • vacuum.i ∧ middle.i ≫ scaled = q^30 • middle.i ∧
    symPart.i ≫ scaled = q^14 • symPart.i ∧ adjPart.i ≫ scaled = q^36 • adjPart.i := by
  obtain ⟨a,ha⟩ := line vacuum (by decide) 0 (by rw [twist_pow,← pow_mul]; rfl)
  obtain ⟨b,hb⟩ := line middle (by decide) 15 (by rw [twist_pow,← pow_mul,qmod]; rfl)
  obtain ⟨c,hc⟩ := line symPart (by decide) 7 (by rw [twist_pow,← pow_mul]; rfl)
  obtain ⟨d,hd⟩ := line adjPart (by decide) 18 (by rw [twist_pow,← pow_mul,qmod]; rfl)
  have eq := congrArg (fun m => tr (V ⊗ V) (m ≫ scaled)) decomp
  simp only [Preadditive.add_comp,map_add,contribution ha,contribution hb,contribution hc,
    contribution hd,Category.id_comp] at eq
  rw [scaled,map_smul,← close_trace,SpecialLinearFour.Spin.close_crossing _ _ _ (θ vector),
    map_smul,tr_id,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := signs a b c d eq
  simp only [signed,Bool.false_eq_true,↓reduceIte,Coef.root_val] at ha hb hc hd
  exact ⟨ha,hb,hc,hd⟩

private theorem eigen {a : Label} {p : Retract (X a) (V ⊗ V)} {s t : ℂ}
    (e : p.i ≫ scaled = s • p.i) (v : q^12 * t = s) :
    p.i ≫ B.hom = t • p.i := by
  apply smul_right_injective _ (pow_ne_zero 12 (q_prim.ne_zero (by decide)))
  dsimp only
  rw [smul_smul,v]
  simpa only [scaled,vector_phase,Linear.comp_smul] using e

/-- All four eigenvalues in the order vacuum, vector, symmetric, adjoint. -/
theorem spectrum :
    vacuum.i ≫ (β_ V V).hom = e0 • vacuum.i ∧ middle.i ≫ (β_ V V).hom = e1 • middle.i ∧
    symPart.i ≫ (β_ V V).hom = q^2 • symPart.i ∧ adjPart.i ≫ (β_ V V).hom = (-1 : ℂ) • adjPart.i := by
  obtain ⟨a,b,c,d⟩ := scaled_spectrum
  exact ⟨eigen a (by rw [e0,← pow_add,pow_zero]; exact q_prim.pow_eq_one),
    eigen b (by rw [e1,← pow_add]),eigen c (by rw [← pow_add]),
    eigen d (by rw [← q24,← pow_add])⟩

theorem eig : middle.i ≫ (β_ V V).hom = e1 • middle.i := spectrum.2.1

theorem middle_eigen : (β_ V V).hom ≫ proj middle = e1 • proj middle := by
  have c : (β_ V V).hom ≫ proj middle = proj middle ≫ (β_ V V).hom := by
    apply simple_ext
    intro a f
    rw [← Category.assoc,← Category.assoc,through middle (by decide),through middle (by decide)]
    split <;> simp
  rw [c,proj,Category.assoc,eig,Linear.comp_smul]

private theorem skein_part {a : Label} {p : Retract (X a) (V ⊗ V)} {t : ℂ}
    (e : p.i ≫ B.hom = t • p.i) (n : t ≠ 0) :
    proj p ≫ (B.hom - q^2 • B.inv) = (t - q^2 * t⁻¹) • proj p := by
  have inv : p.i ≫ B.inv = t⁻¹ • p.i := by
    apply smul_right_injective _ n
    dsimp only
    rw [smul_inv_smul₀ n,← Linear.smul_comp,← e,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rw [proj,Category.assoc,Preadditive.comp_sub,Linear.comp_smul,e,inv,smul_smul,← sub_smul,
    Linear.comp_smul]

/-- The two exceptional channels are the corrections to the Hecke relation. -/
theorem skein_V : (β_ V V).hom - q^2 • (β_ V V).inv =
    (q^2-1) • 𝟙 (V ⊗ V) + skein e0 • proj vacuum + skein e1 • proj middle := by
  have nz := q_prim.ne_zero (by decide)
  obtain ⟨a,b,c,d⟩ := spectrum
  conv => lhs; rw [← Category.id_comp ((β_ V V).hom - q^2 • (β_ V V).inv),← decomp]
  rw [Preadditive.add_comp,Preadditive.add_comp,Preadditive.add_comp,
    skein_part a (pow_ne_zero _ nz),skein_part b (pow_ne_zero _ nz),
    skein_part c (pow_ne_zero _ nz),skein_part d (by norm_num),← decomp,
    mul_inv_cancel₀ (pow_ne_zero 2 nz),inv_neg,inv_one]
  unfold skein
  module

private theorem preimage {a : Label} {p : Retract (X a) (V ⊗ V)} {t : ℂ}
    (e : p.i ≫ B.hom = t • p.i) (n : t^2 + e1^2 ≠ 0) :
    ∃ g, g ≫ (B.hom ≫ B.hom + e1^2 • 𝟙 (V ⊗ V)) = proj p := by
  refine ⟨p.r ≫ ((t^2 + e1^2)⁻¹ • p.i),?_⟩
  have h : p.i ≫ (B.hom ≫ B.hom + e1^2 • 𝟙 (V ⊗ V)) = (t^2 + e1^2) • p.i := by
    rw [Preadditive.comp_add,Linear.comp_smul,Category.comp_id,← Category.assoc p.i,
      e,Linear.smul_comp,e,smul_smul,← sq,← add_smul]
  rw [Category.assoc,Linear.smul_comp,h,inv_smul_smul₀ n,proj]

private theorem gap_scalar (n : ℕ) (lt : n < 48) (ne : n ≠ 12) : q^n + e1^2 ≠ 0 := by
  rw [ne_eq,add_eq_zero_iff_eq_neg,e1,← pow_mul,← neg_one_mul,← q24,← pow_add,qmod (24+18*2)]
  exact fun h => ne (q_prim.pow_inj lt (by decide) h)

theorem gap : IsIso ((β_ V V).hom ≫ (β_ V V).hom + e1^2 • 𝟙 (V ⊗ V)) := by
  obtain ⟨a,b,c,d⟩ := spectrum
  obtain ⟨l,hl⟩ := preimage a (by rw [e0,← pow_mul,qmod]; exact gap_scalar _ (by decide) (by decide))
  obtain ⟨m,hm⟩ := preimage b (by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero (pow_ne_zero _ (pow_ne_zero _ (q_prim.ne_zero (by decide)))))
  obtain ⟨r,hr⟩ := preimage c (by rw [← pow_mul]; exact gap_scalar _ (by decide) (by decide))
  obtain ⟨s,hs⟩ := preimage d (by
    rw [neg_sq,one_pow,← pow_zero q]; exact gap_scalar _ (by decide) (by decide))
  have hh : (l+m+r+s) ≫ (B.hom ≫ B.hom + e1^2 • 𝟙 (V ⊗ V)) = 𝟙 _ := by
    rw [Preadditive.add_comp,Preadditive.add_comp,Preadditive.add_comp,hl,hm,hr,hs,decomp]
  let := epi_of_epi_fac hh
  exact isIso_of_epi_of_fusionFPDim ℂ _ rfl

end CatLib.WZW.ExceptionalFour
