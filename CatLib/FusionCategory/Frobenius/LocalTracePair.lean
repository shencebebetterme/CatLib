/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:23:28 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.BlockUnitAction

/-! # Restricting the two trace composites of a block

Burciu–Palcoux 2612.01644v2, §10, second proof. The right tensor functors between
two supported full subcategories inherit both adjunctions. Their closed
loops are the original endpoint scalars, on every object of each side.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalTrace
open CategoryTheory MonoidalCategory FusionCenter BlockMorita
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Tensor
variable {A : Type*} [Category* A] [MonoidalCategory A]
  {P Q : ObjectProperty A} {X Y : A}
  (h : ∀ W, P W → Q (W ⊗ X)) (k : ∀ W, Q W → P (W ⊗ Y))

/-- Restriction of right tensoring by a fixed object. -/
def tensor : P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (P.ι ⋙ tensorRight X) (fun W => h W.obj W.property)

def adj (a : ExactPairing X Y) : tensor h ⊣ tensor k :=
  let := a
  let d := tensorRightAdjunction X Y
  { unit :=
      { app W := P.homMk (d.unit.app W.obj)
        naturality := by intro B C f; exact P.hom_ext (d.unit.naturality f.hom) }
    counit :=
      { app W := Q.homMk (d.counit.app W.obj)
        naturality := by intro B C f; exact Q.hom_ext (d.counit.naturality f.hom) }
    left_triangle_components W := Q.hom_ext (d.left_triangle_components W.obj)
    right_triangle_components W := P.hom_ext (d.right_triangle_components W.obj) }

theorem loop (a : ExactPairing X Y) (b : ExactPairing Y X) (W : A) :
    (@tensorRightAdjunction A _ _ X Y a).unit.app W ≫
      (@tensorRightAdjunction A _ _ Y X b).counit.app W =
    rightUnitAction (a.coevaluation' ≫ b.evaluation') W := by
  change ((ρ_ W).inv ≫ W ◁ a.coevaluation' ≫ (α_ W X Y).inv ≫ (𝟙 (W ⊗ X)) ▷ Y) ≫
    ((𝟙 (W ⊗ X)) ▷ Y ≫ (α_ W X Y).hom ≫ W ◁ b.evaluation' ≫ (ρ_ W).hom) = _
  simp only [rightUnitAction, id_whiskerRight, Category.assoc, Category.id_comp,
    Iso.inv_hom_id_assoc, whiskerLeft_comp]
end Tensor

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
  {P Q : ObjectProperty A} {X Y : A}
  (h : ∀ W, P W → Q (W ⊗ X)) (k : ∀ W, Q W → P (W ⊗ Y))
  {U V : A} [Simple U] [Simple V]
  (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))

instance : (tensor h).Additive where
  map_add := by
    intro B C f g
    exact Q.hom_ext (MonoidalPreadditive.add_whiskerRight f.hom g.hom)

instance : (tensor h).Linear ℂ where
  map_smul := by
    intro B C f r
    exact Q.hom_ext (MonoidalLinear.smul_whiskerRight r f.hom X)

theorem adj_scalar (a : ExactPairing X Y) (b : ExactPairing Y X)
    (col : ∀ W, P W → column u W) :
    (adj h k a).unit ≫ (adj k h b).counit =
      unitComponent ℂ u (End.of (a.coevaluation' ≫ b.evaluation')) • 𝟙 (𝟭 P.FullSubcategory) := by
  apply NatTrans.ext
  funext W
  apply P.hom_ext
  exact (loop a b W.obj).trans (rightUnitAction_of_column ℂ u (col W.obj W.property) _)

/-- Both endpoint scalars, evaluated as identities of natural transformations. -/
theorem adj_trace (a : ExactPairing X Y) (b : ExactPairing Y X)
    (col : ∀ W, P W → column u W) (col' : ∀ W, Q W → column v W) :
    ∃ l r : ℂ, (adj h k a).unit ≫ (adj k h b).counit = l • 𝟙 (𝟭 P.FullSubcategory) ∧
      (adj k h b).unit ≫ (adj h k a).counit = r • 𝟙 (𝟭 Q.FullSubcategory) ∧
      l * r = blockPairingNorm ℂ u v a b :=
  ⟨_, _, adj_scalar h k u a b col, adj_scalar k h v b a col', rfl⟩

end CatLib.Frobenius.LocalTrace

namespace CatLib
open CategoryTheory MonoidalCategory

/-- Closing a self-adjoint right tensor action produces the loop scalar
on every object. -/
theorem tensorRightAdjunction_loop {k M : Type*} [Field k] [Category* M] [MonoidalCategory M]
    [Preadditive M] [Linear k M] [MonoidalPreadditive M] [MonoidalLinear k M]
    {X : M} [p : ExactPairing X X] {t : k}
    (h : η_ X X ≫ ε_ X X = t • 𝟙 (𝟙_ M)) (Z : M) :
    (tensorRightAdjunction X X).unit.app Z ≫ (tensorRightAdjunction X X).counit.app Z =
      t • 𝟙 Z := by
  change p.coevaluation' ≫ p.evaluation' = _ at h
  rw [Frobenius.LocalTrace.loop p p, h]
  simp [BlockMorita.rightUnitAction]

end CatLib
