/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:03:09 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Crossed.Obstruction.Change
public import CatLib.TensorCategory.Grading.Crossed.Obstruction.Cocycle

/-! # Galindo's obstruction in fourth group cohomology -/
@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem
open CategoryTheory MonoidalCategory Category FactorTrees FactorTransport
open FactorSquare FactorTranslation
set_option maxHeartbeats 1200000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {G D : Type*} [Group G] [Category* D] [MonoidalCategory D] (P : CrossedSystem G D)
    {g h l m n o i j : G}

variable {k : Type*} [Field k] [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
variable {P} {c : G → G → G → G → kˣ}

theorem Defect.scale [∀ g, (P.twist g).Linear k] (t : P.Defect c) (a : G → G → G → kˣ) :
    (P.scale a).Defect (fun g h l b => c g h l b / fourCoboundary a g h l b) := by
  intro g h l m n o i j b p q u d e v w
  rw [scale_short,scale_long,t b p q u d e v w,smul_smul,smul_smul,
    ← Units.val_mul,← Units.val_mul]
  congr 2
  subst m n o
  simp only [fourCoboundary]
  rw [div_div_eq_mul_div,div_mul_cancel,mul_comm]

namespace PreData
variable (S : PreData k G D) (s : Function.Bijective (algebraMap k (End (𝟙_ D))))

def defect : G → G → G → G → kˣ := (S.data.defect_exists s).choose

theorem hasDefect : S.data.Defect (S.defect s) := (S.data.defect_exists s).choose_spec

include s in
theorem unique (t : S.data.Defect c) : c = S.defect s :=
  (S.line_defect s t).unique (S.line_defect s (S.hasDefect s))

theorem coherent_iff : S.data.Coherent ↔ S.defect s = 1 := by
  rw [S.data.pentagon_iff S.compatible]
  constructor
  · intro H
    symm
    apply S.unique s
    intro g h l m n o i j b p q u d e v w
    rw [H b p q u d e v w]
    simp
  · intro H g h l m n o i j b p q u d e v w
    apply Iso.ext
    simpa only [H,Pi.one_apply,Units.val_one,one_smul] using (S.hasDefect s b p q u d e v w).symm

def change (a : G → G → G → kˣ) : PreData k G D where
  data := S.data.scale a
  compatible := S.data.scale_compatible a S.compatible
  add := S.add
  linear := S.linear

theorem change_defect (a : G → G → G → kˣ) :
    (S.change a).defect s = fun g h l b => S.defect s g h l b / fourCoboundary a g h l b :=
  ((S.change a).unique s (Defect.scale (S.hasDefect s) a)).symm

theorem corrects_iff (a : G → G → G → kˣ) :
    (S.data.scale a).Coherent ↔ ∀ g h l b, S.defect s g h l b = fourCoboundary a g h l b := by
  change (S.change a).data.Coherent ↔ _
  rw [(S.change a).coherent_iff s,S.change_defect]
  simp only [funext_iff,Pi.one_apply,div_eq_one]

universe u
variable {G k : Type u} [Group G] [Field k] [Linear k D] [MonoidalLinear k D]
    (S : PreData k G D) (s : Function.Bijective (algebraMap k (End (𝟙_ D))))

def obstruction := (S.cocycle s (S.hasDefect s)).cohomologyClass

theorem invariant (a : G → G → G → kˣ) : S.obstruction s = (S.change a).obstruction s := by
  unfold obstruction
  apply (IsFourCocycle.cohomologyClass_eq_iff _ _).mpr
  exact ⟨a,fun g h l b => by rw [S.change_defect,div_mul_cancel]⟩

/-- Proposition 3.6, with the correction a unit-valued three-cochain. -/
theorem obstruction_zero :
    S.obstruction s = 0 ↔ ∃ a : G → G → G → kˣ, (S.data.scale a).Coherent := by
  unfold obstruction
  rw [IsFourCocycle.cohomologyClass_eq_zero_iff]
  exact exists_congr fun a => (S.corrects_iff s a).symm

/-- Allow all replacement modifications with the prescribed source and target. -/
theorem exists_coherent :
    S.obstruction s = 0 ↔ ∃ w, ({S.data with omega := w} : CrossedSystem G D).Coherent := by
  rw [S.obstruction_zero s]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨(S.data.scale a).omega,ha⟩
  · rintro ⟨w,hw⟩
    have t (g h l : G) : IsTensorInvertible
        ((S.data.twist g).obj (S.data.factor h l) ⊗ S.data.factor g (h*l)) := by
      let := (S.data.core g).toMonoidal
      exact ((S.data.inv h l).map (S.data.twist g)).tensor (S.data.inv g (h*l))
    choose a ha using fun g h l =>
      exists_unit_smul_iso (factor_scalars s (t g h l)) (w g h l) (S.data.omega g h l)
    have eq : w = fun g h l => scaleIsoByUnit (a g h l) (S.data.omega g h l) :=
      funext fun g => funext fun h => funext fun l => Iso.ext (ha g h l)
    rw [eq] at hw
    exact ⟨a,hw⟩

end PreData
end CatLib.CrossedSystem
