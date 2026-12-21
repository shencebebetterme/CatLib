/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:37:46 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.OrthogonalSum.Exact
public import CatLib.CategoryTheory.Monoidal.CrossedSystemActionComparisons
public import CatLib.CategoryTheory.Linear.MatrixTensor
public import CatLib.TensorCategory.Grading.Clifford.Strong

/-! # Crossed products over arbitrary fields and groups -/
@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem.LinearData
open CategoryTheory Category MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u
variable {k G : Type u} [Field k] [Group G] {D : Type (u+1)} [Category.{u} D] [Abelian D]
    [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    (S : LinearData k G D)

instance : Abelian (Mat_ S.Part) := OrthogonalSum.abelian G D

abbrev singleton : S.Part ⥤ Mat_ S.Part := Mat_.embedding S.Part
abbrev summand (g : G) : D ⥤ Mat_ S.Part :=
  S.embedPiece g ⋙ (S.piece g).ι ⋙ S.singleton

def block (g : G) : Topologizing (Mat_ S.Part) := OrthogonalSum.part D g

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem decomposition : Topologizing.Decomposition S.block := OrthogonalSum.decompose G D

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem singleton_block (X : S.Part) : (S.block (S.degree X)).obj (S.singleton.obj X) :=
  OrthogonalSum.inserted (S.degree X) (show S.Pairs from X).obj

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem summand_block (g : G) (V : D) : (S.block g).obj ((S.summand g).obj V) :=
  OrthogonalSum.inserted g V

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem of_block {g : G} {X : Mat_ S.Part} (p : (S.block g).obj X) :
    ∃ V, Nonempty ((S.summand g).obj V ≅ X) :=
  OrthogonalSum.represent (i := g) (D := D) (X := X) p

def grading : TensorGrading G (Mat_ S.Part) where
  π := S.decomposition.π
  idem := S.decomposition.idem
  orthogonal := S.decomposition.orthogonal
  total := S.decomposition.sum
  one := (S.decomposition.grade _ _).mpr <| (S.block 1).obj.prop_of_iso
    (Functor.Monoidal.εIso S.singleton).symm (S.singleton_block (𝟙_ S.Part))
  tensor {g h X Y} p q := by
    obtain ⟨V,⟨e⟩⟩ := S.of_block ((S.decomposition.grade g X).mp p)
    obtain ⟨W,⟨f⟩⟩ := S.of_block ((S.decomposition.grade h Y).mp q)
    let A : S.Part := (S.tag g).obj V
    let B : S.Part := (S.tag h).obj W
    exact (S.decomposition.grade _ _).mpr <| (S.block (g*h)).obj.prop_of_iso
      ((Functor.Monoidal.μIso S.singleton A B).symm ≪≫ (e ⊗ᵢ f)) (S.singleton_block (A ⊗ B))

theorem graded (X : S.Part) : S.grading.grade (S.degree X) (S.singleton.obj X) :=
  (S.decomposition.grade _ _).mpr (S.singleton_block X)

theorem represent {g : G} {X : Mat_ S.Part} (p : S.grading.grade g X) :
    ∃ V, Nonempty ((S.summand g).obj V ≅ X) :=
  S.of_block ((S.decomposition.grade g X).mp p)

theorem crossed : S.grading.Crossed := by
  intro g
  exact ⟨(S.summand g).obj (𝟙_ D), S.graded ((S.tag g).obj (𝟙_ D)),
    (S.tag_invertible g isTensorInvertible_unit).map S.singleton⟩

end CatLib.CrossedSystem.LinearData
