/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:01:56 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Deligne
public import CatLib.CategoryTheory.Semisimple.LinearTransformations

/-! # Matrix entries of 2-cells

For a split source, 2-cells can be specified independently on each
simple object. In particular the algebra of 2-endomorphisms of the
identity is the function algebra on simple classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory
universe v u w
variable {k : Type w} [Field k] {X Y : TwoVect.{v,u} k}

/-- Forgetting the proof of linearity and exactness preserves all maps. -/
def cellEquiv (F G : X ⟶ Y) : (F ⟶ G) ≃ₗ[k] (F.obj ⟶ G.obj) where
  toFun η := η.hom
  invFun η := cell η
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- In a split source there are no compatibility conditions between the
components on distinct simple representatives. -/
def components (sx : IsSplit k X) (F G : X ⟶ Y) :
    (F ⟶ G) ≃ₗ[k] (∀ i : SimpleClass X, F.obj.obj i.rep ⟶ G.obj.obj i.rep) :=
  cellEquiv F G ≪≫ₗ Semisimple.componentsLinearEquiv k sx X.semisimple F.obj G.obj

@[simp] theorem components_apply (sx : IsSplit k X) {F G : X ⟶ Y} (η : F ⟶ G)
    (i : SimpleClass X) : components sx F G η i = η.hom.app i.rep := rfl

theorem finrank_cells (sx : IsSplit k X) [Fintype (SimpleClass X)] (F G : X ⟶ Y) :
    Module.finrank k (F ⟶ G) =
      ∑ i : SimpleClass X, Module.finrank k (F.obj.obj i.rep ⟶ G.obj.obj i.rep) :=
  (components sx F G).finrank_eq.trans (Module.finrank_pi_fintype k)

/-- The algebra of 2-endomorphisms of the identity 1-cell is a product
of copies of the ground field, one for each simple class. -/
def endIdEquiv (sx : IsSplit k X) : End (𝟙 X) ≃ₐ[k] (SimpleClass X → k) :=
  let e (i : SimpleClass X) := (AlgEquiv.ofBijective (Algebra.ofId k (End i.rep)) (sx _)).symm
  let h : End (𝟙 X) ≃ₗ[k] (SimpleClass X → k) :=
    End.linearEquiv ≪≫ₗ components sx (𝟙 X) (𝟙 X) ≪≫ₗ
      LinearEquiv.piCongrRight (fun i => End.linearEquiv.symm ≪≫ₗ (e i).toLinearEquiv)
  AlgEquiv.ofLinearEquiv h
    (by funext i; exact (e i).map_one)
    (by
      intro a b
      funext i
      exact (e i).map_mul (End.of (a.asHom.hom.app i.rep)) (End.of (b.asHom.hom.app i.rep)))

theorem finrank_endId (sx : IsSplit k X) :
    Module.finrank k (End (𝟙 X)) = rank X := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := X)
  let := Fintype.ofFinite (SimpleClass X)
  rw [(endIdEquiv sx).toLinearEquiv.finrank_eq, Module.finrank_pi, rank, Nat.card_eq_fintype_card]

end CatLib.TwoCategory.TwoVect
