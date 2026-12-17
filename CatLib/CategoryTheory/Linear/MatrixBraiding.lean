/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:31:01 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MatrixTensor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Braiding the additive envelope

The crossing of two finite families permutes `(i,j)` with `(j,i)` and
applies `c(Xᵢ,Yⱼ)` on the unique nonzero entry in each row.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Classical
namespace CatLib.AdditiveEnvelope
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C]

/-- The permutation matrix of the componentwise braiding. -/
def crossing (M N : Mat_ C) : M ⊗ N ≅ N ⊗ M :=
  reindexIso (Equiv.prodComm M.ι N.ι) (fun t => β_ (M.X t.1) (N.X t.2))

theorem crossing_natural {M N P Q : Mat_ C} (f : M ⟶ N) (g : P ⟶ Q) :
    (f ⊗ₘ g) ≫ (crossing N Q).hom = (crossing M P).hom ≫ (g ⊗ₘ f) := by
  funext ⟨i,j⟩ ⟨a,b⟩
  have h := comp_reindexMap_apply (kronecker f g) (K := tensorFamily Q N)
    (Equiv.prodComm N.ι Q.ι) (fun t => (β_ _ _).hom) (i,j) (b,a)
  have e := reindexMap_comp_apply (M := tensorFamily M P) (N := tensorFamily P M)
    (Equiv.prodComm M.ι P.ι) (fun t => (β_ _ _).hom) (kronecker g f) (i,j) (a,b)
  exact h.trans ((braiding_naturality (f i b) (g j a)).trans e.symm)

private theorem crossing_hom (M N : Mat_ C) : (crossing M N).hom =
    reindexMap (M := tensorFamily M N) (N := tensorFamily N M) (Equiv.prodComm M.ι N.ι)
      (fun t => (β_ (M.X t.1) (N.X t.2)).hom) := rfl

omit [BraidedCategory C] in
private theorem assoc_hom (M N P : Mat_ C) : (α_ M N P).hom =
    reindexMap (M := tensorFamily (tensorFamily M N) P) (N := tensorFamily M (tensorFamily N P))
      (Equiv.prodAssoc M.ι N.ι P.ι) (fun i => (α_ (M.X i.1.1) (N.X i.1.2) (P.X i.2)).hom) := rfl

omit [BraidedCategory C] in
private theorem assoc_inv (M N P : Mat_ C) : (α_ M N P).inv =
    reindexMap (M := tensorFamily M (tensorFamily N P)) (N := tensorFamily (tensorFamily M N) P)
      (Equiv.prodAssoc M.ι N.ι P.ι).symm (fun i => (α_ (M.X i.1) (N.X i.2.1) (P.X i.2.2)).inv) := by
  change reindexMap _ _ = _
  congr 1
  funext i
  exact Category.id_comp _

omit [BraidedCategory C] in
private theorem whisker_left (M : Mat_ C) {P Q : Mat_ C} (g : P ⟶ Q) :
    M ◁ g = kronecker (𝟙 M) g := rfl

omit [BraidedCategory C] in
private theorem whisker_right {M N : Mat_ C} (f : M ⟶ N) (P : Mat_ C) :
    f ▷ P = kronecker f (𝟙 P) := rfl

variable [MonoidalPreadditive C]

instance : BraidedCategory (Mat_ C) where
  braiding := crossing
  braiding_naturality_right X _ _ f := crossing_natural (𝟙 X) f
  braiding_naturality_left f Z := crossing_natural f (𝟙 Z)
  hexagon_forward X Y Z := by
    simp only [whisker_left, whisker_right, assoc_hom, crossing_hom, id_eq_reindex,
      kronecker_reindex, reindexMap_comp]
    refine reindexMap_congr (fun i => rfl) (fun i => ?_)
    rcases i with ⟨⟨x,y⟩,z⟩
    change ((α_ (X.X x) (Y.X y) (Z.X z)).hom ≫ (β_ _ _).hom ≫ (α_ _ _ _).hom) ≫ 𝟙 _ = _
    simp only [Category.comp_id, hexagon_forward, ← tensorHom_id, ← id_tensorHom]
    rfl
  hexagon_reverse X Y Z := by
    simp only [whisker_left, whisker_right, assoc_inv, crossing_hom, id_eq_reindex,
      kronecker_reindex, reindexMap_comp]
    refine reindexMap_congr (fun i => rfl) (fun i => ?_)
    rcases i with ⟨x,y,z⟩
    change ((α_ (X.X x) (Y.X y) (Z.X z)).inv ≫ (β_ _ _).hom ≫ (α_ _ _ _).inv) ≫ 𝟙 _ = _
    simp only [Category.comp_id, hexagon_reverse, ← tensorHom_id, ← id_tensorHom]
    rfl

instance : (Mat_.embedding C).Braided where
  braided X Y := by
    funext ⟨⟨⟩,⟨⟩⟩ ⟨⟩
    have h := reindexMap_comp_apply
      (M := tensorFamily ((Mat_.embedding C).obj X) ((Mat_.embedding C).obj Y))
      (N := tensorFamily ((Mat_.embedding C).obj Y) ((Mat_.embedding C).obj X))
      (Equiv.prodComm _ _) (fun t => (β_ _ _).hom) (singletonTensorIso Y X).hom
      (PUnit.unit,PUnit.unit) PUnit.unit
    refine Eq.trans ?_ h.symm
    change ((singletonTensorIso X Y).hom ≫ (Mat_.embedding C).map (β_ X Y).hom) _ _ =
      (β_ X Y).hom ≫ 𝟙 _
    let : Unique ((Mat_.embedding C).obj (X ⊗ Y)).ι := inferInstanceAs (Unique PUnit)
    rw [Mat_.comp_apply, Fintype.sum_unique]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

end CatLib.AdditiveEnvelope
