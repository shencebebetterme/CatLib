/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:01:06 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Crossed.Obstruction.Weight
public import CatLib.TensorCategory.Extension.Associahedron

/-! # Four-cocycle law via the associahedron on invertible pairs -/
@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem
open CategoryTheory MonoidalCategory Category FactorTrees FactorTransport
open FactorSquare FactorTranslation
set_option maxHeartbeats 1200000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
namespace PreData
open OrthogonalSum
variable {k G D : Type*} [Field k] [Group G] [Category* D] [MonoidalCategory D]
    [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
    (S : PreData k G D) {c : G → G → G → G → kˣ}

def lines : ObjectProperty S.Pairs := fun X => IsTensorInvertible X.obj

abbrev Lines := S.lines.FullSubcategory

def lineReassoc : TensorReassociation S.Lines where
  tensor X Y := ⟨S.reassoc.tensor X.obj Y.obj,by
    let := (S.data.core X.obj.degree).toMonoidal
    have p : IsTensorInvertible X.obj.obj := X.property
    have q : IsTensorInvertible Y.obj.obj := Y.property
    exact p.tensor ((q.map (S.data.twist X.obj.degree)).tensor (S.data.inv _ _))⟩
  map f g := S.lines.homMk (S.reassoc.map f.hom g.hom)
  map_id X Y := S.lines.hom_ext (S.reassoc.map_id X.obj Y.obj)
  map_comp f g p q := S.lines.hom_ext (S.reassoc.map_comp f.hom g.hom p.hom q.hom)
  α X Y Z := S.lines.homMk (S.reassoc.α X.obj Y.obj Z.obj)
  naturality f g h := S.lines.hom_ext (S.reassoc.naturality f.hom g.hom h.hom)

variable (s : Function.Bijective (algebraMap k (End (𝟙_ D))))

include s in
theorem line_ne (X : S.Lines) : 𝟙 X ≠ 0 := by
  intro e
  have h : IsTensorInvertible X.obj.obj := X.property
  have w : 𝟙 X.obj.obj = 0 := congrFun (congrArg S.lines.ι.map e) ⟨rfl⟩
  apply one_ne_zero (α := k)
  apply (factor_scalars s h).injective
  rw [map_one,map_zero]
  exact End.ext w

def lineGrades (s : Function.Bijective (algebraMap k (End (𝟙_ D)))) : S.lineReassoc.GradedStructure k G where
  grade X := X.obj.degree
  grade_tensor _ _ := rfl
  orthogonal f h := S.lines.hom_ext (OrthogonalSum.orthogonal f.hom h)
  nonempty g := ⟨⟨(S.tag g).obj (𝟙_ D),isTensorInvertible_unit⟩,rfl,S.line_ne s _⟩
  tensor_nonzero _ _ := S.line_ne s _
  iso X Y Z := (S.lines.isIso_hom_iff _).mp (S.iso X.obj Y.obj Z.obj)
  map_add f f' g := by
    apply S.lines.hom_ext
    change S.products.map (f.hom + f'.hom) g.hom = _
    rw [map_add]
    rfl
  map_add' f g g' := S.lines.hom_ext ((S.products.map f.hom).map_add g.hom g'.hom)
  map_smul r f g := by
    apply S.lines.hom_ext
    change S.products.map (r • f.hom) g.hom = _
    rw [map_smul]
    rfl
  map_smul' r f g := S.lines.hom_ext ((S.products.map f.hom).map_smul r g.hom)

include s in
theorem line_defect (t : S.data.Defect c) : (S.lineGrades s).HasDefect c :=
  fun X Y Z V => S.lines.hom_ext (S.weight t X.obj Y.obj Z.obj V.obj)

include s in
theorem cocycle (t : S.data.Defect c) : IsFourCocycle c :=
  (S.line_defect s t).cocycle

end PreData
end CatLib.CrossedSystem
