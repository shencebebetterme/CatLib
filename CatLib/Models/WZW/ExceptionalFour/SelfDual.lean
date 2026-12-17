/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:09:07 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.ChannelBasis
public import CatLib.Modular.AlgebraicGaussSums
public import CatLib.FusionCategory.Center.DualMultiplicity

/-! # Self-duality at level four in type G₂

A label is distinguished by its twist and whether it occurs in the
square of the vector representation. Both invariants are preserved
by duality, since the vacuum occurs in that square.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalFour
open CategoryTheory MonoidalCategory FusionCenter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

private theorem vector_dual : Nonempty (V ≅ (Vᘁ : S)) := by
  let := simple_rightDual ℂ V
  let e : X empty ≅ 𝟙_ S :=
    eqToIso (congrArg SimpleClass.rep labels_empty) ≪≫ fusionUnitClassRepIso ℂ
  let cup : 𝟙_ S ⟶ V ⊗ V := e.inv ≫ vacuum.i
  have nz : cup ≠ 0 := by
    intro z
    apply inc_ne vacuum
    simpa [cup] using congrArg (fun f => e.hom ≫ f) z
  let u := ρ_ (Vᘁ : S)
  let adj := tensorLeftHomLinearEquiv ℂ (𝟙_ S) V (Vᘁ) V
  let w : (Vᘁ : S) ⟶ V := u.inv ≫ adj.symm cup
  have wn : w ≠ 0 := by
    intro z
    apply (map_ne_zero_iff _ adj.symm.injective).mpr nz
    simpa [w] using congrArg (fun f => u.hom ≫ f) z
  let : IsIso w := isIso_of_hom_simple wn
  exact ⟨(asIso w).symm⟩

private theorem distinguish :
    ∀ a b : Label, exponent a % 48 = exponent b % 48 →
      (Adj vector a ↔ Adj vector b) → a = b := by decide +kernel

/-- Every simple in this category admits a self-pairing. -/
theorem exists_selfDual (a : Label) : Nonempty (X a ≅ ((X a)ᘁ : S)) := by
  let := simple_rightDual ℂ (labels a).rep
  let b := labels.symm (fusionDualClass ℂ (labels a))
  have hb : labels b = fusionDualClass ℂ (labels a) := labels.apply_symm_apply _
  let u : X b ≅ ((X a)ᘁ : S) := eqToIso (congrArg SimpleClass.rep hb) ≪≫ SimpleClass.repOfIso _
  have tw : a.twist = b.twist := by
    rw [← (quantumModel .G₂ 4).twistScalar_eq a,← (quantumModel .G₂ 4).twistScalar_eq b]
    change twistScalar ℂ R (labels a) = twistScalar ℂ R (labels b)
    rw [hb,ribbonTwist_dual_over]
  rw [twist_pow,twist_pow,qmod (exponent a),qmod (exponent b)] at tw
  have ad : Adj vector a ↔ Adj vector b := by
    let v := vector_dual.some
    let t : V ⊗ V ≅ ((V ⊗ V)ᘁ : S) := (v ⊗ᵢ v) ≪≫ (rightDualTensorIso V V).symm
    let := SimpleClass.fintype ℂ S
    have h := (Linear.homCongr ℂ u t).finrank_eq.trans
      (rightDual_hom_finrank ℂ (X a) (V ⊗ V))
    rw [vector_fusion,vector_fusion] at h
    split_ifs at h <;> simp_all only [iff_self]
  have ab := distinguish a b
    (q_prim.pow_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) tw) ad
  exact ⟨eqToIso (congrArg X ab) ≪≫ u⟩

def selfDual (a : Label) : X a ≅ ((X a)ᘁ : S) := (exists_selfDual a).some

end CatLib.WZW.ExceptionalFour
