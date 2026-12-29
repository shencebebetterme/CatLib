/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:00:24 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.Hexagon
public import CatLib.FusionCategory.Center.CharacterProjector
public import CatLib.Modular.HopfLinkCharacters
public import CatLib.CategoryTheory.Monoidal.GrothendieckFaithful
import Mathlib.Tactic.LinearCombination

/-! # A Fibonacci channel in a larger ribbon category

The trace of the self-monodromy on both channels computes the Hopf
link. The two character equations then relate the fifth root on the
trivalent channel to the dimension of the simple.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.Split
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical goldenRatio
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private theorem root_relation {t d : ℂ} (p : IsPrimitiveRoot t 5)
    (d0 : d ≠ 0) (sq : d*d = 1+d)
    (hopf : ((t^2 + d*t) / d) * ((t^2 + d*t) / d) = 1 + (t^2 + d*t) / d) :
    t^2 + d*t + 1 = 0 := by
  field_simp at hopf
  have g : ((t^2 + d*t) - (1+d)) * (t^2 + d*t + 1) = 0 := by
    linear_combination hopf + sq
  refine (mul_eq_zero.mp g).resolve_left fun h => ?_
  have a : t + 1 + d = 0 :=
    (mul_eq_zero.mp (show (t-1) * (t + 1 + d) = 0 by linear_combination h)).resolve_left
      (sub_ne_zero.mpr (p.ne_one (by decide)))
  have b : t^2 + 3*t + 1 = 0 := by
    linear_combination (t + 2 - d)*a + sq
  have c : 55*t + 20 = 0 := by
    linear_combination p.pow_eq_one - (t^3 - 3*t^2 + 8*t - 21) * b
  have : (-125 : ℂ) = 0 := by linear_combination (55*t + 145) * c - 3025*b
  norm_num at this

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) (i : SimpleClass C)

private theorem trace_channel {Y : C} {a : ℂ} (u : Y ⟶ i.rep ⊗ i.rep)
    (v : i.rep ⊗ i.rep ⟶ Y) (split : u ≫ v = 𝟙 Y)
    (ev : u ≫ (β_ i.rep i.rep).hom = a • u) :
    ribbonTrace ℂ r _ ((v ≫ u) ≫ (doubleBraiding i.rep i.rep).hom) =
      a^2 * ribbonTrace ℂ r Y (𝟙 _) := by
  rw [Category.assoc]
  have cyclic := r.trace_cyclic v (u ≫ (doubleBraiding i.rep i.rep).hom)
  have ht : (u ≫ (doubleBraiding i.rep i.rep).hom) ≫ v = a^2 • 𝟙 Y := by
    rw [doubleBraiding,Iso.trans_hom,← Category.assoc u,ev,Linear.smul_comp,ev,
      Linear.smul_comp,Linear.smul_comp,split,smul_smul,sq]
  rw [ht] at cyclic
  exact (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm cyclic).trans
    ((ribbonTrace ℂ r Y).map_smul _ _)

/-- The scalar is a primitive fifth root. Its reciprocal sum is the
negative ribbon dimension, with no positivity assumption. -/
theorem trivalent_phase (dim : fusionFPDim ℂ i.rep = φ)
    (u : i.rep ⊗ i.rep ≅ (𝟙_ C) ⊞ i.rep) :
    ∃ t : ℂ, IsPrimitiveRoot t 5 ∧
      t^2 + ribbonTrace ℂ r i.rep (𝟙 _) * t + 1 = 0 ∧
      (ofIso u).tr ≫ (doubleBraiding i.rep i.rep).hom = t • (ofIso u).tr := by
  let S := ofIso u
  obtain ⟨D⟩ := S.data dim
  obtain ⟨z,q,a,b⟩ := D.eigenvalues dim
  have p : IsPrimitiveRoot (z^2) 5 := by
    simpa only [neg_sq] using (D.primitive q).pow_of_coprime 2 (by decide)
  refine ⟨z^2,p,?_,?_⟩
  · let := SimpleClass.fintype ℂ C
    have ch (f : GrothendieckRing C →+* ℂ) :
        f (GrothendieckRing.of i.rep) * f (GrothendieckRing.of i.rep) =
        1 + f (GrothendieckRing.of i.rep) := by
      rw [← map_mul,← GrothendieckRing.of_tensor,GrothendieckRing.of_iso u,
        GrothendieckRing.of_biprod,GrothendieckRing.of_unit,map_add,map_one]
    apply root_relation p (ribbonDimension_ne_zero_over ℂ r i)
    · rw [ribbonTrace_id_eq_pivotalDimension,← CharacterProjector.pivotalCharacterOver_of]
      exact ch _
    · have v := ch (hopfLinkCharacterOver ℂ r i)
      rw [hopfLinkCharacter_simple_over] at v
      have e : r.sMatrix ℂ i i = (z^2)^2 + ribbonTrace ℂ r i.rep (𝟙 _) * z^2 := by
        have decomp : (doubleBraiding i.rep i.rep).hom =
            (S.cap ≫ S.cup) ≫ (doubleBraiding i.rep i.rep).hom +
            (S.mul ≫ S.tr) ≫ (doubleBraiding i.rep i.rep).hom := by
          rw [← Preadditive.add_comp,S.total,Category.id_comp]
        rw [r.sMatrix_apply ℂ]
        change ribbonTrace ℂ r _ (doubleBraiding i.rep i.rep).hom = _
        rw [decomp,map_add,trace_channel r i S.cup S.cap S.cup_cap b,
          trace_channel r i S.tr S.mul S.tr_mul a,ribbonTrace_tensorUnit,mul_one,mul_comm (z^2)]
      rwa [e] at v
  · change S.tr ≫ _ = _ • S.tr
    rw [doubleBraiding,Iso.trans_hom,← Category.assoc,a,Linear.smul_comp,a,smul_smul,sq]

end CatLib.Fibonacci.Split
