/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:48:13 +08:00
-/
module

public import CatLib.FusionCategory.Center.CharacterProjector
public import CatLib.FusionCategory.Symmetric.IntegralDimension
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv
public import CatLib.FusionRing.Dimension.SignedCharacter
public import Mathlib.FieldTheory.AlgebraicClosure

/-! # Integer spherical dimensions over a characteristic-zero field

Transport the Frobenius–Perron character, whose values are algebraic, to
the ground field. The quotient of global dimensions is the dimension
of the image of its transfer projector, hence an integer. The Perron
bound forces this positive integer to be one. No embedding of the
ground field into the complex numbers is required.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
    [FusionCategory k C]

section
variable [Fintype (SimpleClass C)] (p : PivotalStructure C)
    (z : SimpleClass C → ℤ) (hz : ∀ i, pivotalDimension k p i.rep = z i)

include hz

/-- The quotient of the squared spherical sum by the Frobenius–Perron
global dimension is an ordinary integer when the simple dimensions are. -/
theorem integer_spherical_quotient (hs : p.IsSpherical) :
    ∃ m : ℤ, (∑ i, (z i : ℝ) ^ 2) = m * ∑ i : SimpleClass C, fusionFPDim k i.rep ^ 2 := by
  let := Module.Finite.of_basis (simpleBasis (C := C) k)
  let ρ := fusionFPCharacter (C := C) k
  let K := algebraicClosure ℚ ℝ
  let ξ := ρ.codRestrict K (fun x => mem_algebraicClosure_iff'.mpr
    (((IsIntegral.of_finite ℤ x).map ρ.toIntAlgHom).tower_top (A := ℚ)))
  let σ : K →ₐ[ℚ] k := IsAlgClosed.lift
  let χ := σ.toRingHom.comp ξ
  let d (i : SimpleClass C) := ξ (GrothendieckRing.of i.rep)
  have val (i) : (d i : ℝ) = fusionFPDim k i.rep := fusionFPCharacter_of k i.rep
  have dual (i : SimpleClass C) :
      χ (GrothendieckRing.of (i.repᘁ : C)) = χ (GrothendieckRing.of i.rep) := by
    apply congrArg σ
    apply Subtype.ext
    change fusionFPCharacter k _ = fusionFPCharacter k _
    rw [fusionFPCharacter_of, fusionFPCharacter_of, fusionFPDim_dual_rep]
  let D := ∑ i, d i ^ 2
  have value : (D : ℝ) = ∑ i : SimpleClass C, fusionFPDim k i.rep ^ 2 := by
    change K.subtype D = _
    simp only [D, map_sum, map_pow]
    exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (val i)
  have nz : D ≠ 0 := by
    have pos : 0 < (D : ℝ) := by
      rw [value]
      exact Finset.sum_pos (fun i _ => sq_pos_of_pos (fusionFPDim_rep_pos k i))
        (Finset.univ_nonempty_iff.mpr ⟨fusionUnitClass k⟩)
    exact fun h => pos.ne' (by rw [h]; rfl)
  have code : codegree χ = σ D := by
    dsimp only [D]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_pow σ (d i) 2).symm
  obtain ⟨Y, he⟩ := quotient_is_dimension p χ dual hs
    (code.trans_ne ((map_ne_zero_iff σ σ.injective).mpr nz))
  let m := ∑ i : SimpleClass C, (Module.finrank k (i.rep ⟶ Y) : ℤ) * z i
  have dim : pivotalDimension k p Y = m := by
    rw [pivotalDimension_sum_simples]
    simp [m, hz]
  rw [code, dim, div_eq_iff ((map_ne_zero_iff σ σ.injective).mpr nz)] at he
  have lifted : ∑ i, (z i : K) ^ 2 = (m : K) * D := by
    apply σ.injective
    simpa only [map_sum, map_pow, map_mul, map_intCast, hz] using! he
  refine ⟨m, ?_⟩
  rw [← value]
  simpa only [map_sum, map_pow, map_mul, map_intCast] using! congrArg K.subtype lifted

/-- Each integer-valued simple spherical dimension attains its Perron
bound in absolute value. -/
theorem fpDim_eq_abs_of_integer_spherical (hs : p.IsSpherical) (i : SimpleClass C) :
    fusionFPDim k i.rep = |(z i : ℝ)| := by
  let N (a b c : SimpleClass C) := fusionMultiplicity k a.rep b.rep c.rep
  let d (a : SimpleClass C) := fusionFPDim k a.rep
  have pos : ∀ a, 0 < d a := fusionFPDim_rep_pos k
  have mult (a b) : d a * d b = ∑ c, (N a b c : ℝ) * d c :=
    (fusionFPDim_tensor k a.rep b.rep).symm.trans (fusionFPDim_sum_simples k _)
  have zmult (a b) : z a * z b = ∑ c, (N a b c : ℤ) * z c := by
    have h := (pivotalDimension_tensor k p a.rep b.rep).symm.trans
      (pivotalDimension_sum_simples k p _)
    simp only [hz] at h
    unfold N fusionMultiplicity
    exact_mod_cast h
  have zn (a) : z a ≠ 0 := by
    intro ha
    exact simple_quantumDimension_ne_zero (X := a.rep) k (p.iso.app a.rep)
      ((hz a).trans (by rw [ha, Int.cast_zero]))
  let u := fusionUnitClass (C := C) k
  have le (a) : |(z a : ℝ)| ≤ d a := by
    have m (b c) : (z b : ℂ) * z c = ∑ j, ((N b c j : ℤ) : ℂ) * z j := by
      exact_mod_cast zmult b c
    have h := SignedDimension.norm_le N (fun b c j => (N b c j : ℤ)) d
      (fun _ _ _ => by simp) pos mult (fun b => (z b : ℂ))
      ⟨u, Int.cast_ne_zero.mpr (zn u)⟩ m a
    rwa [Complex.norm_intCast] at h
  have sqle (a) (_ : a ∈ Finset.univ) : (z a : ℝ) ^ 2 ≤ d a ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le a) 2
  have positive : 0 < ∑ a, (z a : ℝ) ^ 2 :=
    Finset.sum_pos (fun a _ => sq_pos_of_ne_zero (Int.cast_ne_zero.mpr (zn a)))
      (Finset.univ_nonempty_iff.mpr ⟨u⟩)
  obtain ⟨m, eq⟩ := integer_spherical_quotient k p z hz hs
  change _ = (m : ℝ) * ∑ a, d a ^ 2 at eq
  have dp : 0 < ∑ a, d a ^ 2 := positive.trans_le (Finset.sum_le_sum sqle)
  have mp : 0 < (m : ℝ) := pos_of_mul_pos_left (eq ▸ positive) dp.le
  have one : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from by
    have : 0 < m := by exact_mod_cast mp
    omega)
  have total : ∑ a, (z a : ℝ) ^ 2 = ∑ a, d a ^ 2 :=
    le_antisymm (Finset.sum_le_sum sqle) (by rw [eq]; exact le_mul_of_one_le_left dp.le one)
  have e := (Finset.sum_eq_sum_iff_of_le sqle).mp total i (Finset.mem_univ _)
  exact (sq_eq_sq₀ (pos i).le (abs_nonneg _)).mp (by rw [sq_abs, e])

end

/-- An integral-valued spherical dimension implies FP integrality, over any
algebraically closed field of characteristic zero. -/
theorem integral_of_integer_spherical_over (p : PivotalStructure C) (hs : p.IsSpherical)
    (h : ∀ i : SimpleClass C, ∃ z : ℤ, pivotalDimension k p i.rep = z) :
    IsIntegralFusion (C := C) k := by
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  choose z hz using h
  intro X
  refine ⟨∑ i : SimpleClass C, (Module.finrank k (i.rep ⟶ X) : ℤ) * |z i|, ?_⟩
  rw [fusionFPDim_sum_simples]
  simp [fpDim_eq_abs_of_integer_spherical k p z hz hs]

/-- EGNO 9.9.11. A symmetric fusion category in characteristic zero is integral. -/
theorem integral_of_symmetric_over [SymmetricCategory C] : IsIntegralFusion (C := C) k :=
  integral_of_integer_spherical_over k _ (symmetricRibbon C).isSpherical fun i =>
    symmetricDimension_int k i.rep

end CatLib
