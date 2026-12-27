/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:37:53 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Category
public import CatLib.CategoryTheory.Semisimple.TensorComparison
public import CatLib.Models.GradedVec.LineTensor

/-! # Extending comparisons from pairs of lines

The bifunctor `(X,Y) ↦ F.obj (N.tensor X Y)` is bilinear before we choose
an associator for `N`. A comparison with `F.obj X ⊗ F.obj Y` on homogeneous
lines therefore extends to a natural isomorphism on all graded spaces.
-/

@[expose] public section

universe z
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib

universe u

/-- Every simple graded space has scalar endomorphisms, since it is isomorphic
to a homogeneous line `GradedVec.line k a`. -/
theorem GradedVec.isSplit (k I : Type u) [Field k] : IsSplit k (GradedVec k I) := by
  intro X _
  obtain ⟨a, ⟨q⟩⟩ := GradedVec.line_iso_simple k X
  exact bijective_algebraMap_end_of_iso q (GradedVec.line_scalars k a)

namespace FusionMultiplicity.Rules

variable {I : Type z} {M : Type} {k : Type z} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I] [Field k]
  (N : Rules I M)

/-- Apply the channel bifunctor to isomorphisms `X ≅ X'` and `Y ≅ Y'`. -/
def mapTensorIso {X X' Y Y' : GradedVec k I} (f : X ≅ X') (g : Y ≅ Y') :
    N.tensor X Y ≅ N.tensor X' Y' where
  hom := N.tensorHom f.hom g.hom
  inv := N.tensorHom f.inv g.inv
  hom_inv_id := by rw [tensorHom_comp, f.hom_inv_id, g.hom_inv_id, tensorHom_id]
  inv_hom_id := by rw [tensorHom_comp, f.inv_hom_id, g.inv_hom_id, tensorHom_id]

section Bifunctor
variable {C : Type*} [Category* C] (F : GradedVec k I ⥤ C)

/-- Postcompose the channel tensor product with `F` in both variables. -/
def tensorPost : GradedVec k I ⥤ GradedVec k I ⥤ C where
  obj X :=
    { obj Y := F.obj (N.tensor X Y)
      map g := F.map (N.tensorHom (𝟙 X) g)
      map_id Y := by rw [tensorHom_id, F.map_id]
      map_comp g h := by rw [← F.map_comp, tensorHom_comp, Category.id_comp] }
  map f :=
    { app Y := F.map (N.tensorHom f (𝟙 Y))
      naturality Y Y' g := by
        change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
        rw [← F.map_comp, ← F.map_comp, tensorHom_comp, tensorHom_comp,
          Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id] }
  map_id X := by
    ext Y
    change F.map (N.tensorHom (𝟙 X) (𝟙 Y)) = 𝟙 _
    rw [tensorHom_id, F.map_id]
  map_comp f g := by
    ext Y
    change F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, tensorHom_comp, Category.id_comp]

variable [Preadditive C]

instance [F.Additive] : (N.tensorPost F).Additive where
  map_add := by
    intros
    ext
    exact (congrArg F.map (N.tensorHom_add_id _ _)).trans F.map_add

instance [F.Additive] (X : GradedVec k I) : ((N.tensorPost F).obj X).Additive where
  map_add := by
    intros
    exact (congrArg F.map (N.tensorHom_id_add _ _)).trans F.map_add

variable [Linear k C] [F.Linear k]

instance : (N.tensorPost F).Linear k where
  map_smul := by
    intros
    ext
    exact (congrArg F.map (N.tensorHom_smul_id _ _)).trans (F.map_smul _ _)

instance (X : GradedVec k I) : ((N.tensorPost F).obj X).Linear k where
  map_smul := by
    intros
    exact (congrArg F.map (N.tensorHom_id_smul _ _)).trans (F.map_smul _ _)

end Bifunctor

variable {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (F : GradedVec k I ⥤ C)

/-- Given comparisons `F (line a) ⊗ F (line b) ≅ F (N.tensor (line a) (line b))`,
extend them by bilinearity to a natural comparison for arbitrary graded spaces. -/
def comparisonOfLines [F.Additive] [F.Linear k] (v : ∀ a b : I,
    F.obj (GradedVec.line k a) ⊗ F.obj (GradedVec.line k b) ≅
      F.obj (N.tensor (GradedVec.line k a) (GradedVec.line k b))) :
    curriedTensorPre F ≅ N.tensorPost F := by
  let (X : GradedVec k I) : ((curriedTensorPre F).obj X).Additive :=
    inferInstanceAs (F ⋙ tensorLeft (F.obj X)).Additive
  let (X : GradedVec k I) : ((curriedTensorPre F).obj X).Linear k :=
    inferInstanceAs ((F ⋙ tensorLeft (F.obj X)).Linear k)
  let split := GradedVec.isSplit k I
  refine Semisimple.bilinearIso k split (GradedVec.semisimple k) split (GradedVec.semisimple k)
    (curriedTensorPre F) (N.tensorPost F) (fun i j => ?_)
  let a := (GradedVec.simpleClassEquiv k).symm i
  let b := (GradedVec.simpleClassEquiv k).symm j
  have hi : SimpleClass.of (GradedVec.line k a) = i :=
    (GradedVec.simpleClassEquiv k).apply_symm_apply i
  have hj : SimpleClass.of (GradedVec.line k b) = j :=
    (GradedVec.simpleClassEquiv k).apply_symm_apply j
  let u : i.rep ≅ GradedVec.line k a :=
    eqToIso (congrArg SimpleClass.rep hi.symm) ≪≫ SimpleClass.repOfIso _
  let w : j.rep ≅ GradedVec.line k b :=
    eqToIso (congrArg SimpleClass.rep hj.symm) ≪≫ SimpleClass.repOfIso _
  exact (F.mapIso u ⊗ᵢ F.mapIso w) ≪≫ v a b ≪≫ F.mapIso (N.mapTensorIso u w).symm

omit [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Simultaneous naturality in `f` and `g`, with the given formula for `N.tensorHom`. -/
theorem comparison_naturality (μ : curriedTensorPre F ≅ N.tensorPost F)
    {X X' Y Y' : GradedVec k I} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ ((μ.app X').app Y').hom =
      ((μ.app X).app Y).hom ≫ F.map (N.tensorHom f g) := by
  have hL : F.obj X' ◁ F.map g ≫ ((μ.app X').app Y').hom =
      ((μ.app X').app Y).hom ≫ F.map (N.tensorHom (𝟙 X') g) :=
    (μ.hom.app X').naturality g
  have hR : F.map f ▷ F.obj Y ≫ ((μ.app X').app Y).hom =
      ((μ.app X).app Y).hom ≫ F.map (N.tensorHom f (𝟙 Y)) :=
    congrArg (fun α => NatTrans.app α Y) (μ.hom.naturality f)
  erw [tensorHom_def, N.tensorHom_whisker f g, F.map_comp, Category.assoc,
    hL, ← Category.assoc, hR, Category.assoc]
  rfl

end FusionMultiplicity.Rules
end CatLib
