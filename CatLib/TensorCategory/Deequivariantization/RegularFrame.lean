/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:24:02 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.RegularColumns
public import CatLib.TensorCategory.Deequivariantization.DescentMonoidal
public import CatLib.TensorCategory.Deequivariantization.Translation
public import CatLib.TensorCategory.Module.RegularAlgebraModule

/-! # The unit frame on the de-equivariantized copy of `Rep(G)`

Let `F : Repₖ(G) ⥤ C` and `A = F(kᴳ)`. The module `F(V) ⊗ A` has
a natural family of columns `sᵥ : A ⟶ F(V) ⊗ A`. For any basis `b` of
`V`, the columns `s_(b i)` split this module into copies of the regular
module. The equivariant structure acts by `g ⋅ sᵥ = s_(ρ(g)v)`.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §8.23.
-/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization
open CategoryTheory MonoidalCategory FiniteGroupRepresentations
open Functor.Monoidal Functor.OplaxMonoidal Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {C : Type*} [Category* C]
    [MonoidalCategory C] (F : FDRep k G ⥤ C) [F.Monoidal] (V : FDRep k G)

local notation "A" => Mon.X (functionAlgebra k G)
local notation "R" => Mon.X (algebra F)
local notation "L" => Monad.free (rightModuleMonad (R))

/-- The image of `δₓ ↦ ρ(x)v ⊗ δₓ` as a right module map. -/
def moduleColumn (v : V) : RightModules.regular (R) ⟶ (L).obj (F.obj V) where
  f := F.map (column V v) ≫ δ F V (A)
  h := by
    change (F.map (column V v) ≫ δ F V (A)) ▷ F.obj (A) ≫
        (α_ _ _ _).hom ≫ F.obj V ◁ (μ F (A) (A) ≫ F.map (pointwise k G)) =
      (μ F (A) (A) ≫ F.map (pointwise k G)) ≫ F.map (column V v) ≫ δ F V (A)
    rw [Category.assoc, ← F.map_comp_assoc, ← column_mul]
    simp only [F.map_comp, map_whiskerRight, map_whiskerLeft, map_associator,
      Category.assoc, μ_δ_assoc, comp_whiskerRight, whiskerLeft_comp]
    erw [μ_δ F V (A), Category.comp_id]

/-- The coordinate projection corresponding to a functional `ℓ : V →ₗ[k] k`. -/
def moduleRow (l : V →ₗ[k] k) : (L).obj (F.obj V) ⟶ RightModules.regular (R) where
  f := μ F V (A) ≫ F.map (row V l)
  h := by
    change (μ F V (A) ≫ F.map (row V l)) ▷ F.obj (A) ≫ μ F (A) (A) ≫ F.map (pointwise k G) =
      ((α_ _ _ _).hom ≫ F.obj V ◁ (μ F (A) (A) ≫ F.map (pointwise k G))) ≫
        μ F V (A) ≫ F.map (row V l)
    rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← F.map_comp, row_mul]
    simp only [F.map_comp, map_whiskerLeft, map_associator, Category.assoc,
      μ_δ_assoc, whiskerRight_μ_δ_assoc, whiskerLeft_comp]
    rfl

@[reassoc] theorem moduleColumn_natural {W : FDRep k G} (f : V ⟶ W) (v : V) :
    moduleColumn F V v ≫ (L).map (F.map f) = moduleColumn F W (f.hom.hom.hom v) := by
  apply Monad.Algebra.Hom.ext
  change (F.map (column V v) ≫ δ F V (A)) ≫ F.map f ▷ F.obj (A) =
    F.map (column W _) ≫ δ F W (A)
  rw [Category.assoc, δ_natural_left, ← F.map_comp_assoc, column_natural]

/-- The column of a pure tensor factors through the two columns, with
the tensorator of `F` on the first two factors. -/
theorem moduleColumn_tensor (W : FDRep k G) (v : V) (w : W) :
    (moduleColumn F (V ⊗ W) (v ⊗ₜ[k] w)).f =
      (moduleColumn F V v).f ≫ F.obj V ◁ (moduleColumn F W w).f ≫
        (α_ _ _ _).inv ≫ μ F V W ▷ F.obj (A) := by
  change F.map (column (V ⊗ W) _) ≫ δ F (V ⊗ W) (A) =
    (F.map (column V v) ≫ δ F V (A)) ≫ F.obj V ◁ (F.map (column W w) ≫ δ F W (A)) ≫ _
  rw [← column_tensor V W v w]
  simp only [F.map_comp, map_whiskerLeft, map_associator_inv, Category.assoc,
    μ_δ_assoc, μ_δ, Category.comp_id, whiskerLeft_comp]
  rfl

/-- At the trivial line the column is precisely the left unitor and the unit of `F`. -/
theorem moduleColumn_unit :
    (moduleColumn F (𝟙_ (FDRep k G)) (1 : k)).f =
      (λ_ (F.obj (A))).inv ≫ ε F ▷ F.obj (A) := by
  change F.map (column (𝟙_ (FDRep k G)) _) ≫ δ F _ _ = _
  rw [column_unit, map_leftUnitor_inv]
  simp

/-- Right translation of the algebra changes the vector by the original action. -/
theorem moduleColumn_translate (g : G) (v : V) :
    (moduleColumn F V v).f ≫ F.obj V ◁ F.map (translate k G g) =
      F.map (translate k G g) ≫ (moduleColumn F V (V.ρ g v)).f := by
  change (F.map (column V v) ≫ δ F V (A)) ≫ _ = _ ≫ F.map (column V _) ≫ δ F V (A)
  rw [Category.assoc, δ_natural_right, ← F.map_comp_assoc, column_translate, F.map_comp,
    Category.assoc]

variable [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
    [F.Additive] [F.Linear k]

/-- The columns give a linear map from `V` to the module vectors. -/
def moduleColumns : V →ₗ[k] (RightModules.regular (R) ⟶ (L).obj (F.obj V)) where
  toFun := moduleColumn F V
  map_add' v w := by
    apply Monad.Algebra.Hom.ext
    change F.map (columns V (v+w)) ≫ δ F V (A) =
      F.map (columns V v) ≫ δ F V (A) + F.map (columns V w) ≫ δ F V (A)
    rw [map_add, F.map_add, Preadditive.add_comp]
  map_smul' a v := by
    apply Monad.Algebra.Hom.ext
    change F.map (columns V (a • v)) ≫ δ F V (A) = a • (F.map (columns V v) ≫ δ F V (A))
    rw [map_smul, F.map_smul, Linear.smul_comp]

omit [F.Additive] in
/-- The dual coordinates satisfy `sᵥ ≫ pₗ = ℓ(v) • 𝟙 A`. -/
theorem moduleColumn_row (v : V) (l : V →ₗ[k] k) :
    moduleColumn F V v ≫ moduleRow F V l = l v • 𝟙 _ := by
  apply Monad.Algebra.Hom.ext
  change (F.map (column V v) ≫ δ F V (A)) ≫ μ F V (A) ≫ F.map (row V l) =
    l v • 𝟙 (F.obj (A))
  rw [Category.assoc, δ_μ_assoc, ← F.map_comp, column_row, F.map_smul, F.map_id]

omit [F.Linear k] [MonoidalLinear k C] [Linear k C] in
/-- Every basis gives a splitting of `F(V) ⊗ A` into regular summands. -/
theorem sum_moduleRow_column {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) :
    ∑ i, moduleRow F V (b.coord i) ≫ moduleColumn F V (b i) = 𝟙 _ := by
  apply (rightModuleMonad (R)).forget.map_injective
  rw [Functor.map_sum]
  change ∑ i, (μ F V (A) ≫ F.map (row V (b.coord i))) ≫
    F.map (column V (b i)) ≫ δ F V (A) = 𝟙 (F.obj V ⊗ F.obj (A))
  simp only [Category.assoc, ← F.map_comp_assoc, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← F.map_sum, sum_row_column, F.map_id, Category.id_comp, μ_δ]

end CatLib.Deequivariantization
