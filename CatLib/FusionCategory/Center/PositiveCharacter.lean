/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Modular.CategoricalDimensionQuotient
public import CatLib.FusionCategory.Center.DimensionSquare

/-! # Frobenius–Perron dimension of the actual Drinfeld center

Restriction pulls a positive character of the base Grothendieck ring up
to a positive character of the center. Central induction then gives the
square formula for spectral Frobenius–Perron dimensions.
-/

@[expose] public section

noncomputable section

namespace CatLib.ModularDimension
open CatLib.FusionCenter

open CatLib CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  (χ : GrothendieckRing C →+* ℝ)

private theorem character_multiplicative (i j : SimpleClass C) :
    χ (GrothendieckRing.of i.rep) * χ (GrothendieckRing.of j.rep) = ∑ k : SimpleClass C,
      (fusionMultiplicity ℂ i.rep j.rep k.rep : ℝ) * χ (GrothendieckRing.of k.rep) := by
  rw [← map_mul, ← GrothendieckRing.of_tensor, GrothendieckRing.of_eq_sum_simples ℂ]
  simp [fusionMultiplicity, zsmul_eq_mul]

/-- A positive real character computes the spectral Frobenius–Perron
global dimension of its category. -/
theorem globalFPDim_of_character (hpos : ∀ i : SimpleClass C, 0 < χ (GrothendieckRing.of i.rep)) :
    fusionGlobalFPDim (C := C) ℂ = ∑ i : SimpleClass C, χ (GrothendieckRing.of i.rep)^2 := by
  let e := (Fintype.equivFin (SimpleClass C)).symm
  have hd : (categoryTable ℂ e).DimensionCharacter (fun i => χ (GrothendieckRing.of (e i).rep)) := by
    refine ⟨fun i => hpos _, fun i j => ?_⟩
    rw [character_multiplicative]
    exact (Equiv.sum_comp e _).symm
  rw [← categoryTable_globalFPDim ℂ e, FusionTable.globalFPDim]
  simp only [hd.fpDim_eq]
  exact Equiv.sum_comp e (fun i => χ (GrothendieckRing.of i.rep)^2)

/-- A positive real character is invariant under duality. Tensoring with a
dual transposes the fusion matrix, so pairing with the character itself
gives the same scalar on both sides. -/
theorem character_rightDual (hpos : ∀ i : SimpleClass C, 0 < χ (GrothendieckRing.of i.rep)) (X : C) :
    χ (GrothendieckRing.of (Xᘁ : C)) = χ (GrothendieckRing.of X) := by
  let f (i : SimpleClass C) := χ (GrothendieckRing.of i.rep)
  have ch (V : C) (i : SimpleClass C) :
      χ (GrothendieckRing.of V)*f i = ∑ j, (fusionMatrix ℂ V j i : ℝ)*f j := by
    dsimp [f]
    rw [← map_mul, ← GrothendieckRing.of_tensor, GrothendieckRing.of_eq_sum_simples ℂ]
    simp [fusionMatrix, fusionMultiplicity, zsmul_eq_mul]
  let n := ∑ i, f i*f i
  have nz : n ≠ 0 := (Finset.sum_pos (fun i _ => mul_pos (hpos i) (hpos i))
    (Finset.univ_nonempty_iff.mpr ⟨fusionUnitClass ℂ⟩)).ne'
  apply mul_right_cancel₀ nz
  calc
    _ = ∑ i, (χ (GrothendieckRing.of (Xᘁ : C))*f i)*f i := by simp [n,Finset.mul_sum,mul_assoc]
    _ = ∑ i, ∑ j, (fusionMatrix ℂ X i j : ℝ)*f j*f i := by
      simp_rw [ch,Finset.sum_mul,fusionMatrix_rightDual]
      rfl
    _ = ∑ j, (χ (GrothendieckRing.of X)*f j)*f j := by
      rw [Finset.sum_comm]
      simp_rw [ch,Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by simp [n,Finset.mul_sum,mul_assoc]

/-- A simple-positive real character is positive on every nonzero object. -/
theorem character_positive (hpos : ∀ i : SimpleClass C, 0 < χ (GrothendieckRing.of i.rep))
    (V : C) (hn : 𝟙 V ≠ 0) : 0 < χ (GrothendieckRing.of V) := by
  have ex : ∃ i : SimpleClass C, 0 < Module.finrank ℂ (i.rep ⟶ V) := by
    by_contra! hz
    have zero (i : SimpleClass C) : Module.finrank ℂ (i.rep ⟶ V) = 0 := by simpa using hz i
    have hd := hom_finrank_map_eq_sum_simples ℂ (𝟭 C) V V
    simp [zero] at hd
    let : Nontrivial (V ⟶ V) := ⟨_, _, hn⟩
    exact (Module.finrank_pos (R := ℂ) (M := (V ⟶ V))).ne' hd
  obtain ⟨i,hi⟩ := ex
  change 0 < χ (GrothendieckRing.of V)
  rw [GrothendieckRing.of_eq_sum_simples ℂ V]
  simp only [map_sum,zsmul_eq_mul,Int.cast_natCast,map_mul,map_natCast]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hpos j).le)
    ⟨i,Finset.mem_univ _,mul_pos (Nat.cast_pos.mpr hi) (hpos i)⟩

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- The center forgetful functor induces a ring homomorphism on object classes. -/
def forgetRingHom : GrothendieckRing (Center C) →+* GrothendieckRing C :=
  GrothendieckRing.lift (fun Z => GrothendieckRing.of Z.1)
    (fun e => GrothendieckRing.of_iso ((Center.forget C).mapIso e))
    (fun S h => GrothendieckRing.of_shortExact (S.map (Center.forget C)) (h.map_of_exact _))
    (fun Z W => GrothendieckRing.of_tensor Z.1 W.1) GrothendieckRing.of_unit

omit [Linear ℂ C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)] [IsFusionCategory ℂ (Center C)]
    [Fintype (SimpleClass (Center C))] in
@[simp] theorem forgetRingHom_of (Z : Center C) :
    forgetRingHom (GrothendieckRing.of Z) = GrothendieckRing.of Z.1 := GrothendieckRing.lift_of ..

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
private theorem positive_forget (hpos : ∀ i : SimpleClass C, 0 < χ (GrothendieckRing.of i.rep))
    (b : SimpleClass (Center C)) : 0 < χ (GrothendieckRing.of b.rep.1) := by
  apply character_positive χ hpos
  intro hh
  exact id_nonzero b.rep ((Center.forget C).map_injective (by rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_zero]; exact hh))

/-- The center has Frobenius–Perron dimension equal to the square of that
of the base whenever the base is equipped with a positive character. -/
theorem center_globalFPDim_square (hpos : ∀ i : SimpleClass C, 0 < χ (GrothendieckRing.of i.rep))
    : fusionGlobalFPDim (C := Center C) ℂ = (fusionGlobalFPDim (C := C) ℂ)^2 := by
  rw [globalFPDim_of_character (χ.comp forgetRingHom) (by simpa using positive_forget χ hpos),
    globalFPDim_of_character χ hpos]
  simpa using center_globalDimension_square χ (fun i => character_rightDual χ hpos i.rep)

/-- ENO Proposition 8.22 for a base with a modular categorification of its
center. Both central square identities come from the induction adjunction. -/
theorem base_quotient_isIntegral {I : Type*} [Fintype I] [DecidableEq I]
    {D : ModularDatum ℂ I} (Q : D.Categorification (Center C))
    (p : PivotalStructure C) (ht : CenterTwistInducedBy p Q.ribbon.toBraidingTwist)
    (hpd : ∀ i : SimpleClass C, pivotalDimension ℂ p (i.repᘁ : C) = pivotalDimension ℂ p i.rep)
    (hpos : ∀ i : SimpleClass C, 0 < χ (GrothendieckRing.of i.rep))
    : IsIntegral ℤ ((∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) /
      (fusionGlobalFPDim (C := C) ℂ : ℂ)) := by
  let ψ := χ.comp forgetRingHom
  have h := category_quotient_isIntegral Q (fun b => ψ (GrothendieckRing.of b.rep))
    (by simpa [ψ] using positive_forget χ hpos) (character_multiplicative ψ)
  rw [center_ribbon_globalDimension_square p Q.ribbon ht hpd, center_globalFPDim_square χ hpos] at h
  push_cast at h
  exact IsIntegral.of_pow (by decide : 0 < 2) (by simpa [div_pow] using h)

end CatLib.ModularDimension
