/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:58:41 +08:00
-/
module

public import CatLib.Models.SlTwo.IsingGenerator
public import CatLib.Models.SlTwo.Fields.Sine
public import CatLib.Models.TambaraYamagami.CategoricalDimension
public import CatLib.Models.TambaraYamagami.Cyclic

/-! # Realizing small dimensions by simple objects of fusion categories -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCategory
open CategoryTheory MonoidalCategory SlTwo Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

def Realizes (d : ℝ) : Prop :=
  ∃ (C : Type 1) (_ : Category.{0} C) (_ : FusionCategory ℂ C)
    (i : SimpleClass C), fusionFPDim ℂ i.rep = d

open TambaraYamagami in
theorem root_realized (n : ℕ) [NeZero n] : Realizes (√(n:ℝ)) := by
    let χ := cyclicBicharacter n
    let τ := cyclicTau n 1
    refine ⟨TambaraYamagami.Category χ τ,inferInstance,inferInstance,
      simpleEquiv χ τ .duality,?_⟩
    rw [simple_fpDim,dimension_duality,ZMod.card]

theorem seven_realized : Realizes (1+2*cos (2*π/7)) := by
  refine ⟨SU2 5,inferInstance,inferInstance,SU2.labels 5 2,(SU2.data 5).fpDim 2 |>.trans ?_⟩
  simpa using (SlTwo.Field.second (k:=5) (by decide))

theorem product_realized (X Y : Witt.Model ℂ) (i : SimpleClass X.C) (j : SimpleClass Y.C) :
    Realizes (fusionFPDim ℂ i.rep * fusionFPDim ℂ j.rep) := by
  suffices ∀ Z : Witt.Model ℂ, Witt.Product X Y Z →
      Realizes (fusionFPDim ℂ i.rep * fusionFPDim ℂ j.rep) from this _ (X.tensorProduct Y)
  intro Z p
  refine ⟨Z.C,inferInstance,inferInstance,p.simplePairs.1 (i,j),?_⟩
  rw [fusionFPDim_iso ℂ (p.simplePairs.2 i j),fusionFPDim_tensor,
    fusionFPDim_map ℂ p.F (fun A B => (Functor.Monoidal.μIso p.F A B).symm)
      (Functor.Monoidal.εIso p.F).symm,
    fusionFPDim_map ℂ p.G (fun A B => (Functor.Monoidal.μIso p.G A B).symm)
      (Functor.Monoidal.εIso p.G).symm]

theorem twenty_realized : Realizes ((1+√5)/√2) := by
  have e : qdim 2 1 = √2 := by
    rw [qdim_eq_div_sin]
    norm_num
    rw [show π*2/4 = π/2 by ring,sin_pi_div_two,div_eq_iff (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h := product_realized (SU2.wittModel 3) (SU2.wittModel 2)
    (SU2.labels 3 2) (SU2.labels 2 1)
  change Realizes (fusionFPDim ℂ ((SU2.data 3).labels 2).rep *
    fusionFPDim ℂ ((SU2.data 2).labels 1).rep) at h
  rw [(SU2.data 3).fpDim,(SU2.data 2).fpDim,qdim_two_level_three,e] at h
  have u : (1+√5)/√2 = (1+√5)/2*√2 := by
    rw [div_eq_iff (by positivity),mul_assoc,← sq,Real.sq_sqrt (by norm_num)]
    ring
  rwa [u]

end CatLib.FusionCategory
