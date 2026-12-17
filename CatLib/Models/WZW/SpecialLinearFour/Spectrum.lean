/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:24:21 +08:00
-/
module

public import CatLib.Models.WZW.SpecialLinearFour.Channels
public import CatLib.Models.WZW.SpecialLinearFour.Dimensions
public import CatLib.FusionCategory.CondensableOrder

/-! # Two eigenvalues and the Hecke relation for the A₃ vector -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SpecialLinearFour.Spin
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

open MonoidalLinear Frobenius.Alexander

abbrev B := β_ V V
def D := vector.twist • B.hom

theorem twist_naturality {a : Label} {A : S} (f : X a ⟶ A) :
    f ≫ R.θ.hom.app A = a.twist • f := by
  have t := R.θ.hom.naturality f
  change f ≫ R.θ.hom.app A = R.θ.hom.app (X a) ≫ f at t
  simp [t, θ, Linear.smul_comp]

theorem D_sq {a : Label} (f : X a ⟶ V ⊗ V) : (f ≫ D) ≫ D = a.twist • f := by
  rw [← twist_naturality, R.tensor, θ vector]
  simp [MonoidalCategory.tensorHom_def, smul_whiskerRight, whiskerLeft_smul, D, B, doubleBraiding,
    Linear.smul_comp, Linear.comp_smul]

private theorem line {a : Label} (p : Retract (X a) (V ⊗ V)) (h : Adj vector a) :
    ∃ t : ℂ, t^2 = a.twist ∧ p.i ≫ D = t • p.i := by
  obtain ⟨t,e⟩ := span h (inc_ne p) (p.i ≫ D)
  refine ⟨t, smul_left_injective ℂ (inc_ne p) ?_,e.symm⟩
  have s := D_sq p.i
  rw [← e, Linear.smul_comp, ← e, smul_smul, ← sq] at s
  exact s

private theorem contribution {a : Label} {p : Retract (X a) (V ⊗ V)} {t : ℂ}
    (e : p.i ≫ D = t • p.i) : tr (V ⊗ V) (proj p ≫ D) = t * dim a := by
  rw [proj, Category.assoc, e, Linear.comp_smul, map_smul, smul_eq_mul, ← proj, tr_proj]


theorem twist_vector : vector.twist = q^15 := by rw [twist_pow]; rfl
theorem twist_wedge : wedge.twist = (q^10)^2 := by rw [twist_pow, ← pow_mul]; rfl
theorem twist_sym : sym.twist = (q^18)^2 := by rw [twist_pow, ← pow_mul]; rfl

open scoped ComplexConjugate in
private theorem signs {d f : ℂ} (hd : d^2 = wedge.twist) (hf : f^2 = sym.twist)
    (h : d * dim wedge + f * dim sym = vector.twist^2 * dim vector) :
    d = -(q^10) ∧ f = q^18 := by
  rw [twist_wedge] at hd
  rw [twist_sym] at hf
  have same : dim sym = dim wedge := by
    rw [dim_eq, dim_eq wedge, show coeff sym = coeff wedge by decide]
  rw [same,twist_vector,← pow_mul] at h
  have a : q^34 * q^10 = -(q^12) := by
    rw [← pow_add,show 34+10=32+12 by decide,pow_add,q32,neg_one_mul]
  have b : q^34 * q^18 = conj (q^12) := by
    have hq : ‖q‖ = 1 := by simp [q, Complex.norm_exp]
    rw [← Complex.inv_eq_conj (show ‖q ^ 12‖ = 1 by simp [hq])]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add,← pow_add]
    exact q_prim.pow_eq_one
  have c : q^34 * q^(15*2) = 1 := by rw [← pow_add]; exact q_prim.pow_eq_one
  have re : 0 < (q^12).re := by
    rw [q,← Complex.exp_nat_mul,Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    norm_num
    constructor <;> linarith [Real.pi_pos]
  have im : 0 < (q^12).im := by
    rw [q,← Complex.exp_nat_mul,Complex.exp_im]
    refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_) <;>
      norm_num <;> linarith [Real.pi_pos]
  have t := congrArg (q^34 * ·) h
  rcases eq_or_eq_neg_of_sq_eq_sq d (q^10) hd with rfl | rfl <;>
    rcases eq_or_eq_neg_of_sq_eq_sq f (q^18) hf with rfl | rfl
  all_goals try exact ⟨rfl,rfl⟩
  all_goals
    simp only [mul_add,← mul_assoc,mul_neg,neg_mul,a,b,c,one_mul] at t
    have u := congrArg Complex.re t
    have w := congrArg Complex.im t
    simp only [Complex.add_re,Complex.neg_re,Complex.add_im,Complex.neg_im,Complex.conj_re,
      Complex.conj_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] at u w
    exfalso
    nlinarith [dim_pos vector, mul_pos re (dim_pos wedge), mul_pos im (dim_pos wedge)]

theorem spectrum :
    exterior.i ≫ D = -(q^10) • exterior.i ∧ symmetric.i ≫ D = q^18 • symmetric.i := by
  obtain ⟨d,hd,ed⟩ := line exterior (by decide)
  obtain ⟨f,hf,ef⟩ := line symmetric (by decide)
  have eq := congrArg (fun m ↦ tr (V ⊗ V) (m ≫ D)) decomp
  rw [Preadditive.add_comp,map_add,contribution ed,contribution ef, Category.id_comp,
    D, map_smul, ← close_trace, close_crossing _ _ _ (θ vector), map_smul, tr_id,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq] at eq
  obtain ⟨rfl,rfl⟩ := signs hd hf eq
  exact ⟨ed,ef⟩

def eigen := -(q^10) / vector.twist

theorem eig : exterior.i ≫ B.hom = eigen • exterior.i := by
  apply smul_right_injective _ (twist_ne vector)
  dsimp only
  rw [smul_smul, eigen, mul_div_cancel₀ _ (twist_ne _)]
  simpa only [D, Linear.comp_smul] using spectrum.1

def δ := (q^18 - q^10) / q^15
def κ := (q^2)⁻¹

theorem κ_ne : κ ≠ 0 := inv_ne_zero (pow_ne_zero _ q_ne)

private theorem diff {a : Label} {p : Retract (X a) (V ⊗ V)} {t : ℂ}
    (e : p.i ≫ D = t • p.i) (n : t ≠ 0)
    (h : t^2 - κ * vector.twist^2 = δ * vector.twist * t) :
    proj p ≫ (B.hom - κ • B.inv) = δ • proj p := by
  have ei : t • (p.i ≫ B.inv) = vector.twist • p.i := by
    simpa only [D, Linear.smul_comp, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Linear.comp_smul] using congrArg (· ≫ B.inv) e.symm
  have eh : vector.twist • (p.i ≫ B.hom) = t • p.i := by
    simpa only [D, Linear.comp_smul] using e
  have k : p.i ≫ (B.hom - κ • B.inv) = δ • p.i := by
    apply smul_right_injective _ (twist_ne vector)
    apply smul_right_injective _ n
    dsimp only
    rw [Preadditive.comp_sub, Linear.comp_smul,smul_sub, eh, smul_sub,
      smul_comm vector.twist κ,smul_comm t κ,smul_comm t vector.twist,ei]
    simp only [smul_smul, ← sub_smul]
    congr 1
    linear_combination h
  rw [proj, Category.assoc, k, Linear.comp_smul]

theorem skein : B.hom - κ • B.inv = δ • 𝟙 (V ⊗ V) := by
  have z := q_ne
  conv => lhs; rw [← Category.id_comp (B.hom - κ • B.inv), ← decomp]
  rw [Preadditive.add_comp,
    diff spectrum.1 (neg_ne_zero.mpr (pow_ne_zero _ z)) (by
      rw [twist_vector,κ,δ]; field_simp; ring),
    diff spectrum.2 (pow_ne_zero _ z) (by rw [twist_vector,κ,δ]; field_simp),
    ← smul_add, decomp]

private theorem preimage {a : Label} (p : Retract (X a) (V ⊗ V)) (h : a.twist + wedge.twist ≠ 0) :
    ∃ g, g ≫ (B.hom ≫ B.hom + eigen ^ 2 • 𝟙 (V ⊗ V)) = proj p := by
  have eq : vector.twist ^ 2 • (p.i ≫ (B.hom ≫ B.hom + eigen ^ 2 • 𝟙 (V ⊗ V))) =
      (a.twist + wedge.twist) • p.i := by
    rw [Preadditive.comp_add, Linear.comp_smul, Category.comp_id, smul_add, add_smul,
      smul_smul, eigen, div_pow, neg_sq, mul_div_cancel₀ _ (pow_ne_zero _ (twist_ne vector)),
      ← twist_wedge]
    congr 1
    simpa only [D, Linear.comp_smul, Linear.smul_comp, smul_smul, sq, Category.assoc] using D_sq p.i
  refine ⟨p.r ≫ ((a.twist + wedge.twist)⁻¹ • vector.twist^2 • p.i), ?_⟩
  rw [Category.assoc, Linear.smul_comp, Linear.smul_comp, eq, inv_smul_smul₀ h, proj]

theorem gap : IsIso (B.hom ≫ B.hom + eigen ^ 2 • 𝟙 (V ⊗ V)) := by

  obtain ⟨l,hl⟩ := preimage exterior (by rw [← two_mul]; exact mul_ne_zero two_ne_zero (twist_ne _))
  obtain ⟨m,hm⟩ := preimage symmetric (by
    rw [twist_sym,twist_wedge,← pow_mul,← pow_mul,ne_eq,add_eq_zero_iff_eq_neg,
      ← neg_one_mul,← q32,← pow_add]
    intro e
    exact (by decide : (18*2 : ℕ) ≠ 32 + 10*2) (q_prim.injOn_pow (by decide) (by decide) e))
  have hh : (l+m) ≫ (B.hom ≫ B.hom + eigen ^ 2 • 𝟙 (V ⊗ V)) = 𝟙 _ := by
    rw [Preadditive.add_comp, hl, hm, decomp]
  let := epi_of_epi_fac hh
  exact isIso_of_epi_of_fusionFPDim ℂ _ rfl

end CatLib.WZW.SpecialLinearFour.Spin
