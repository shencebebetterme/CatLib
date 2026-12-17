/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:45:16 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.ReverseCap

/-! # Nesting the opposite evaluations

Under object involutivity the negative evaluation at `X` is the positive
evaluation at `X#`. The tensor law on the negative side follows by applying
the positive law to `Y#` and `X#` in that order.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
  {A D X Y : B}

/-- Contracting the middle two factors of four can be written either
as a right contraction tensored on the right or a left contraction
tensored on the left. -/
theorem contract_middle (A : B) (f : G.obj D X ⟶ G.unit) (Y : B) :
    eqToHom (G.assoc_obj (G.obj A D) X Y).symm ≫ G.R (contractRight A f) Y =
      G.α A D (G.obj X Y) ≫ G.L A (contractLeft f Y) := by
  simp only [contractRight, contractLeft, MonoidStructure.α, G.R_comp, G.L_comp,
    G.R_eq, G.L_eq, eqToHom_trans_assoc]
  rw [reassoc_of% (transport_right (G.RL A f Y) _)]
  simp only [eqToHom_trans]

/-- Compare nested contractions when the two interior and exterior caps
are replaced by isomorphic caps after renaming their right inputs. -/
def contractMiddleIso {U V : B} (x : X = U) (y : Y = V)
    {f : G.obj D U ⟶ G.unit} {g : G.obj A V ⟶ G.unit}
    {f' : G.obj D X ⟶ G.unit} {g' : G.obj A Y ⟶ G.unit}
    (i : f' ≅ eqToHom (congrArg (G.obj D) x) ≫ f)
    (j : g' ≅ eqToHom (congrArg (G.obj A) y) ≫ g) :
    eqToHom (congrArg (G.obj (G.obj A D)) (congrArg₂ G.obj x y)) ≫
      eqToHom (G.assoc_obj (G.obj A D) U V).symm ≫ G.R (contractRight A f) V ≫ g ≅
    G.α A D (G.obj X Y) ≫ G.L A (contractLeft f' Y) ≫ g' := by
  subst U V
  simp only [eqToHom_refl, Category.id_comp] at i j ⊢
  rw [reassoc_of% (contract_middle A f Y)]
  let e : contractLeft f Y ≅ contractLeft f' Y :=
    eqToHom (G.assoc_obj D X Y).symm ◁ᵢ
      ((rightTensor G Y).map₂Iso i.symm ▷ᵢ eqToHom (G.left_obj Y))
  exact G.α A D (G.obj X Y) ◁ᵢ
    (((leftTensor G A).map₂Iso e ▷ᵢ g) ≪≫ (G.L A (contractLeft f' Y) ◁ᵢ j.symm))

namespace Surface

/-- Transport both sheets of a positive evaluation along an object equality. -/
theorem positive_transport {S : Surface G} (p : X = Y) :
    (S.positive X).ev =
      eqToHom (congrArg (fun Z => G.obj Z (S.dual Z)) p) ≫ (S.positive Y).ev := by
  subst Y
  rw [eqToHom_refl, Category.id_comp]

variable {S : Surface G} (p : S.PositiveNested) (w : S.InvolutiveFolds)

/-- The tensor law for opposite evaluations, obtained by reversing both
objects and the order of the two factors. -/
def PositiveNested.negative (X Y : B) : (S.negative (G.obj X Y)).ev ≅
    eqToHom (congrArg (fun A => G.obj A (G.obj X Y)) (p.dual_tensor X Y)) ≫
    G.α (S.dual Y) (S.dual X) (G.obj X Y) ≫
    G.L (S.dual Y) (contractLeft (S.negative X).ev Y) ≫ (S.negative Y).ev := by
  refine w.opposite _ ≪≫ whiskerLeftIso _
    (eqToIso (positive_transport (S := S) (p.dual_tensor X Y)) ≪≫
      whiskerLeftIso _ (p.positive _ _)) ≪≫ eqToIso ?_ ≪≫
    whiskerLeftIso (eqToHom (congrArg (fun A => G.obj A (G.obj X Y)) (p.dual_tensor X Y)))
      (contractMiddleIso (w.twice X).symm (w.twice Y).symm (w.opposite X) (w.opposite Y))
  simp only [eqToHom_trans_assoc]

/-- Involutive folds extend the positive tensor laws to both orientations. -/
def PositiveNested.toNested : S.Nested where
  toPositiveNested := p
  negative := p.negative w

end Surface
end CatLib.TwoCategory.StateSum
