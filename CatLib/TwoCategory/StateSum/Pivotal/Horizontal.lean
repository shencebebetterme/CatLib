/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:06:52 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Surface
public import CatLib.TwoCategory.Rewriting
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! # Cutting a spherical diagram through a simple intermediate region

If `Y` is simple, a coupon on a composite `X ⟶ Y ⟶ Z` given by
horizontal composition factors after division by the value of the
`Y`-sphere. In particular, `dim(f ≫ g) * dim(Y) = dim(f) * dim(g)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
variable {B : Type*} [Bicategory B] {X Y Z : B} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Closing the inner strand of two adjacent coupons and then the outer
one evaluates the joint planar diagram. -/
theorem Ambi.comp_horizontal (a : Ambi f) (b : Ambi g) (u : f ⟶ f) (v : g ⟶ g) :
    (a.comp b).left (horizontal u v) =
      a.left ((ρ_ f).inv ≫ f ◁ b.left v ≫ (ρ_ f).hom ≫ u) := by
  rw [horizontal_flip]
  simp only [left, comp, Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit,
    Bicategory.Adjunction.compCounit]
  calc
    _ = a.out.unit ⊗≫ f ◁ b.out.unit ▷ a.star ⊗≫ f ◁ v ▷ b.star ▷ a.star ⊗≫
        (u ▷ (g ≫ b.star) ≫ f ◁ b.back.counit) ▷ a.star ⊗≫ a.back.counit := by bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

namespace Surface
variable [Strict B] {G : MonoidStructure B} (S : Surface G)
  (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]
  [SimpleObject G.unit] (lin : TensorLinear k G)

omit [SimpleObject G.unit] in
/-- Collapse the inner loop using the fact that `End(𝟙 Y)` is scalar. -/
theorem collapse [SimpleObject Y] (u : f ⟶ f) (v : g ⟶ g) :
    (S.planar.dual (f ≫ g)).left (horizontal u v) =
      (S.planar.trace k Y Z).tr g v • (S.planar.dual f).left u := by
  rw [(S.compatible.comp f g).left, Ambi.comp_horizontal]
  let := LocallyFiniteSemisimple.finite (k := k) Y Y
  obtain ⟨r,hr⟩ := endomorphism_simple_eq_smul_id k ((S.planar.dual g).left v)
  change _ = scalar k Y ((S.planar.dual g).left v) • _
  rw [← hr, map_smul, scalar_id, smul_eq_mul, mul_one, LocallyLinear.whiskerLeft_smul,
    whiskerLeft_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.inv_hom_id_assoc]
  exact map_smul ((S.planar.leftTrace k X Y).tr f) r u

/-- Evaluating the inner planar trace first gives the same scalar trace. -/
theorem evaluate_left (u : f ⟶ f) :
    (S.trace k lin X Y).tr f u = (S.trace k lin X X).tr (𝟙 X) ((S.planar.dual f).left u) :=
  congrArg (scalar k G.unit) (S.front_left u)

/-- One simple region separates the two adjacent coupons. -/
theorem horizontal_trace [SimpleObject Y] (u : f ⟶ f) (v : g ⟶ g) :
    (S.trace k lin X Z).tr (f ≫ g) (horizontal u v) =
      (S.planar.trace k Y Z).tr g v * (S.trace k lin X Y).tr f u := by
  rw [S.evaluate_left k lin (horizontal u v), S.collapse k, map_smul, smul_eq_mul,
    ← S.evaluate_left k lin u]

/-- Evaluate a closed loop on a simple region as a planar trace times a sphere. -/
theorem evaluate_simple [SimpleObject Y] (v : g ⟶ g) :
    (S.trace k lin Y Z).tr g v = (S.planar.trace k Y Z).tr g v *
      (S.trace k lin Y Y).tr (𝟙 Y) (𝟙 (𝟙 Y)) := by
  let := LocallyFiniteSemisimple.finite (k := k) Y Y
  obtain ⟨r,hr⟩ := endomorphism_simple_eq_smul_id k ((S.planar.dual g).left v)
  rw [S.evaluate_left k lin v]
  change _ = scalar k Y ((S.planar.dual g).left v) * _
  rw [← hr, map_smul, map_smul, scalar_id, smul_eq_mul, smul_eq_mul, mul_one]

/-- The product of evaluations is the horizontal evaluation times the
sphere value of the separating region. -/
theorem cut [SimpleObject Y] (u : f ⟶ f) (v : g ⟶ g) :
    (S.trace k lin X Z).tr (f ≫ g) (horizontal u v) *
      (S.trace k lin Y Y).tr (𝟙 Y) (𝟙 (𝟙 Y)) =
        (S.trace k lin X Y).tr f u * (S.trace k lin Y Z).tr g v := by
  rw [S.horizontal_trace k lin, S.evaluate_simple k lin v, mul_comm _ ((S.trace k lin X Y).tr f u),
    mul_assoc]

/-- The dimension of a strand in the chosen surface data. -/
def dim (f : X ⟶ Y) : k := (S.trace k lin X Y).tr f (𝟙 f)

/-- The denominator is nonzero for a simple intermediate object. -/
theorem dim_comp [SimpleObject Y] (f : X ⟶ Y) (g : Y ⟶ Z) :
    S.dim k lin (f ≫ g) = S.dim k lin f * S.dim k lin g / S.dim k lin (𝟙 Y) := by
  apply (eq_div_iff (S.planar.sphere_ne_zero k lin (S.positive Y))).mpr
  simpa only [horizontal_id, id_whiskerRight] using! S.cut k lin (𝟙 f) (𝟙 g)

end Surface
end CatLib.TwoCategory.StateSum
