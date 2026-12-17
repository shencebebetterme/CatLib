/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 00:41:09 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.VectorChannels
public import CatLib.Models.WZW.SymplecticFour.VectorSigns
public import CatLib.FusionCategory.CondensableOrder

/-! # Spectrum and skein relation of the vector braiding
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour.Spin

open CategoryTheory MonoidalCategory Limits FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000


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

theorem spectrum :
    vacuum.i ≫ D = (-1 : ℂ) • vacuum.i ∧ exterior.i ≫ D = -(ζ^3) • exterior.i ∧
    symmetric.i ≫ D = ζ^4 • symmetric.i := by
  obtain ⟨a,ha,ea⟩ := line vacuum (by decide)
  obtain ⟨d,hd,ed⟩ := line exterior (by decide)
  obtain ⟨f,hf,ef⟩ := line symmetric (by decide)
  have eq := congrArg (fun m ↦ tr (V ⊗ V) (m ≫ D)) decomp
  rw [Preadditive.add_comp, Preadditive.add_comp, map_add, map_add, contribution ea,
    contribution ed, contribution ef, dim_empty, Complex.ofReal_one, mul_one, Category.id_comp,
    D, map_smul, ← close_trace, close_crossing _ _ _ (θ vector), map_smul, tr_id,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := signs ha hd hf eq
  exact ⟨ea,ed,ef⟩

def eigen := -(ζ ^ 3) / vector.twist

theorem eig : exterior.i ≫ B.hom = eigen • exterior.i := by
  apply smul_right_injective _ (twist_ne vector)
  dsimp only
  rw [smul_smul, eigen, mul_div_cancel₀ _ (twist_ne _)]
  simpa only [D, Linear.comp_smul] using spectrum.2.1

private theorem diff {a : Label} {p : Retract (X a) (V ⊗ V)} {t z : ℂ}
    (e : p.i ≫ D = t • p.i) (n : t ≠ 0)
    (h : t^2 - ζ^7 = (ζ^4 - ζ^3)*z*t) :
    proj p ≫ (B.hom - B.inv) = (δ * z) • proj p := by
  have ei : t • (p.i ≫ B.inv) = vector.twist • p.i := by
    simpa only [D, Linear.smul_comp, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Linear.comp_smul] using congrArg (· ≫ B.inv) e.symm
  have eh : vector.twist • (p.i ≫ B.hom) = t • p.i := by
    simpa only [D, Linear.comp_smul] using e
  rw [← scaled_delta, ← vector_sq] at h
  have k : p.i ≫ (B.hom - B.inv) = (δ*z) • p.i := by
    apply smul_right_injective _ (twist_ne vector)
    apply smul_right_injective _ n
    dsimp only
    rw [Preadditive.comp_sub, smul_sub, eh, smul_sub, smul_comm t vector.twist, ei]
    simp only [smul_smul, ← sub_smul]
    congr 1
    linear_combination h
  rw [proj, Category.assoc, k, Linear.comp_smul]

theorem skein : B.hom - B.inv = δ • (𝟙 (V ⊗ V) + (dim vector : ℂ) • proj vacuum) := by
  have nz := ζ_primitive.ne_zero (by decide)
  conv => lhs; rw [← Category.id_comp (B.hom - B.inv), ← decomp]
  rw [Preadditive.add_comp, Preadditive.add_comp,
    diff (z := 1 + (dim vector : ℂ)) spectrum.1 (by simp) (by linear_combination -skein_dim),
    diff (z := 1) spectrum.2.1 (neg_ne_zero.mpr (pow_ne_zero _ nz)) (by ring),
    diff (z := 1) spectrum.2.2 (pow_ne_zero _ nz) (by ring), ← decomp]
  module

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
  have h6 : wedge.twist = ζ ^ 6 := by rw [twist_wedge, ← pow_mul]
  have n6 : ζ ^ 6 ≠ 1 := fun e ↦ (by decide : ¬16 ∣ 6) ((ζ_primitive.pow_eq_one_iff_dvd _).mp e)
  obtain ⟨g,hg⟩ := preimage vacuum (by
    rw [twist_vac, h6, add_comm, ne_eq, add_eq_zero_iff_eq_neg, ← ζ_eight]
    intro e
    exact (by decide : (6 : ℕ) ≠ 8) (ζ_primitive.injOn_pow (by decide) (by decide) e))
  obtain ⟨l,hl⟩ := preimage exterior (by rw [← two_mul]; exact mul_ne_zero two_ne_zero (twist_ne _))
  obtain ⟨m,hm⟩ := preimage symmetric (by
    rw [twist_sym, ← pow_mul, show 4*2 = 8 by decide, ζ_eight, h6, add_comm, ← sub_eq_add_neg]
    exact sub_ne_zero.mpr n6)
  have hh : (g+l+m) ≫ (B.hom ≫ B.hom + eigen ^ 2 • 𝟙 (V ⊗ V)) = 𝟙 _ := by
    rw [Preadditive.add_comp, Preadditive.add_comp, hg, hl, hm, decomp]
  let := epi_of_epi_fac hh
  exact isIso_of_epi_of_fusionFPDim ℂ _ rfl

end CatLib.WZW.SymplecticFour.Spin
