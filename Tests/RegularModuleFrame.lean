/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:27:59 +08:00
-/
import CatLib.TensorCategory.Deequivariantization.RegularFrame

/-! # The regular module of an arbitrary tensor image of `Rep(G)` -/

open CategoryTheory CatLib CatLib.Deequivariantization CatLib.FiniteGroupRepresentations
open MonoidalCategory
universe u

variable {k G : Type u} [Field k] [Group G] [Fintype G] (V : FDRep k G)
    {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
    [Linear k C] [MonoidalLinear k C] (F : FDRep k G ⥤ C) [F.Monoidal] [F.Additive] [F.Linear k]

example (v : V) (g : G) :
    (moduleColumn F V v).f ≫ F.obj V ◁ F.map (translate k G g) =
      F.map (translate k G g) ≫ (moduleColumn F V (V.ρ g v)).f :=
  moduleColumn_translate F V g v

example (v : V) (l : V →ₗ[k] k) :
    moduleColumn F V v ≫ moduleRow F V l = l v • 𝟙 _ :=
  moduleColumn_row F V v l

example {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) :
    ∑ i, moduleRow F V (b.coord i) ≫ moduleColumn F V (b i) = 𝟙 _ :=
  sum_moduleRow_column F V b

#print axioms CatLib.FiniteGroupRepresentations.column_translate
#print axioms CatLib.FiniteGroupRepresentations.column_tensor
#print axioms CatLib.FiniteGroupRepresentations.sum_row_column
#print axioms CatLib.Deequivariantization.moduleColumns
#print axioms CatLib.Deequivariantization.moduleColumn_natural
#print axioms CatLib.Deequivariantization.moduleColumn_translate
#print axioms CatLib.Deequivariantization.moduleColumn_tensor
#print axioms CatLib.Deequivariantization.moduleColumn_row
#print axioms CatLib.Deequivariantization.sum_moduleRow_column
