/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:10:10 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Quotient
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Braided and symmetric monoidal quotients

Etingof–Ostrik, Remark 2.8(1). The braiding descends through every
tensor-stable congruence. The quotient functor preserves it.
-/

@[expose] public section
namespace CatLib.TensorStable
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] (r : HomRel C)
    [Congruence r] [TensorStable r]
local notation "Q" => CategoryTheory.Quotient r
local notation "F" => CategoryTheory.Quotient.functor r

instance quotientBraided [BraidedCategory C] : BraidedCategory Q where
  braiding X Y := (F).mapIso (β_ X.as Y.as)
  braiding_naturality_right := by
    rintro X _ _ ⟨f⟩
    exact congrArg (F).map (BraidedCategory.braiding_naturality_right X.as f)
  braiding_naturality_left := by
    rintro _ _ ⟨f⟩ Z
    exact congrArg (F).map (BraidedCategory.braiding_naturality_left f Z.as)
  hexagon_forward X Y Z := congrArg (F).map (BraidedCategory.hexagon_forward X.as Y.as Z.as)
  hexagon_reverse X Y Z := congrArg (F).map (BraidedCategory.hexagon_reverse X.as Y.as Z.as)

instance projectBraided [BraidedCategory C] : (F).Braided where
  braided X Y := by
    change 𝟙 _ ≫ (F).map (β_ X Y).hom = (F).map (β_ X Y).hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

instance quotientSymmetric [SymmetricCategory C] : SymmetricCategory Q where
  symmetry X Y := congrArg (F).map (SymmetricCategory.symmetry X.as Y.as)

end CatLib.TensorStable
