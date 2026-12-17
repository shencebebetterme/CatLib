/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:54:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OpenDiagrams

/-! # A cut with no remaining strands -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) {T : C}

variable {X Y Z : C} {U V W : Word C}

namespace Family

def empty : Family r (𝟙_ C) where
  holds U V f := Traced r U V (f ≫ (λ_ V.obj).hom)
  pre he hf := by rw [Category.assoc]; exact Traced.pre he hf
  post hf he := by
    rw [Category.assoc,leftUnitor_naturality,← Category.assoc]
    exact Traced.post hf he
  scale hc hf := by rw [Linear.smul_comp]; exact Traced.scale hc hf
  add {U V f} W hf := by
    have h := Traced.whiskerRight hf W
    convert h using 1
    monoidal
  loop {U V W f} hf := by
    have h := Traced.loop hf
    rw [← close_post]
    convert h using 2
    monoidal

end Family

end CatLib.Frobenius.Alexander
