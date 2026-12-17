/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:20:57 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.RegularAlgebra

/-! # The regular module of a representation

For `A = Fun(G,k)` write `V ⊗ A` as the equivariant vector bundle on the
left `G`-torsor. In the frame `sᵥ(δₓ) = ρ(x)v ⊗ δₓ`, right translation
acts on the columns by the original representation. The construction and
the dual projections work over an arbitrary field.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §8.23.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory TannakaDuality.FiniteGroup
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] (V : FDRep k G)
local notation "A" => Mon.X (functionAlgebra k G)
local notation "B" => Pi.basisFun k G

/-- The column `δₓ ↦ ρ(x)v ⊗ δₓ` of the regular module. -/
def columnLinear (v : V) : (G → k) →ₗ[k] V ⊗[k] (G → k) :=
  (B).constr k fun x => V.ρ x v ⊗ₜ[k] B x

@[simp] theorem columnLinear_basis (v : V) (x : G) :
    columnLinear V v (B x) = V.ρ x v ⊗ₜ[k] B x := (B).constr_basis k _ _

/-- Equivariance of the frame for the diagonal left action. -/
def column (v : V) : A ⟶ V ⊗ A where
  hom := InducedCategory.homMk (ModuleCat.ofHom (columnLinear V v))
  comm g := by
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply (B).ext
    intro x
    change columnLinear V v (leftRegular g (B x)) =
      TensorProduct.map (V.ρ g) (leftRegular g) (columnLinear V v (B x))
    rw [leftRegular_basis, columnLinear_basis, columnLinear_basis, TensorProduct.map_tmul,
      leftRegular_basis, map_mul]
    rfl

/-- Evaluation along frames is linear in the chosen vector. -/
def columns : V →ₗ[k] (A ⟶ V ⊗ A) where
  toFun := column V
  map_add' v w := by
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply (B).ext
    intro g
    change columnLinear V (v+w) (B g) = columnLinear V v (B g) + columnLinear V w (B g)
    rw [columnLinear_basis, columnLinear_basis, columnLinear_basis, map_add, TensorProduct.add_tmul]
  map_smul' a v := by
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply (B).ext
    intro g
    change columnLinear V (a • v) (B g) = a • columnLinear V v (B g)
    rw [columnLinear_basis, columnLinear_basis, map_smul, TensorProduct.smul_tmul']

@[reassoc] theorem column_natural {W : FDRep k G} (f : V ⟶ W) (v : V) :
    column V v ≫ f ▷ A = column W (f.hom.hom.hom v) := by
  apply Action.hom_ext
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply (B).ext
  intro x
  have e : f.hom.hom.hom (V.ρ x v) = W.ρ x (f.hom.hom.hom v) :=
    congrArg (fun p => p.hom.hom v) (f.comm x)
  change TensorProduct.map f.hom.hom.hom LinearMap.id (columnLinear V v (B x)) =
    columnLinear W _ (B x)
  rw [columnLinear_basis, TensorProduct.map_tmul, columnLinear_basis, e]
  rfl

omit [Fintype G] in
theorem rightRegular_basis [Finite G] (g x : G) : rightRegular g (B x) = B (x * g⁻¹) := by
  classical
  funext y
  simp [Pi.basisFun_apply, Pi.single_apply, eq_mul_inv_iff_mul_eq]

/-- Translation on `A` conjugates `sᵥ` to `s_(ρ(g)v)`. -/
@[reassoc] theorem column_translate (g : G) (v : V) :
    column V v ≫ V ◁ translate k G g = translate k G g ≫ column V (V.ρ g v) := by
  apply Action.hom_ext
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply (B).ext
  intro x
  change TensorProduct.map LinearMap.id (rightRegular g) (columnLinear V v (B x)) =
    columnLinear V (V.ρ g v) (rightRegular g (B x))
  rw [columnLinear_basis, TensorProduct.map_tmul, rightRegular_basis, columnLinear_basis,
    LinearMap.id_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]

/-- The columns of a tensor product are successive columns of the two factors. -/
@[reassoc] theorem column_tensor (W : FDRep k G) (v : V) (w : W) :
    column V v ≫ V ◁ column W w ≫ (α_ V W A).inv =
      column (V ⊗ W) (v ⊗ₜ[k] w) := by
  apply Action.hom_ext
  simp only [Action.comp_hom, Action.associator_inv_hom]
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply (B).ext
  intro x
  change (TensorProduct.assoc k _ _ _).symm
      (TensorProduct.map LinearMap.id (columnLinear W w) (columnLinear V v (B x))) =
    columnLinear (V ⊗ W) _ (B x)
  rw [columnLinear_basis, TensorProduct.map_tmul, columnLinear_basis, columnLinear_basis]
  rfl

/-- The vector `1` of the trivial line gives the inverse left unitor. -/
theorem column_unit :
    column (𝟙_ (FDRep k G)) (1 : k) = (λ_ A).inv := by
  apply Action.hom_ext
  rw [Action.leftUnitor_inv_hom]
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply (B).ext
  intro x
  change columnLinear (𝟙_ (FDRep k G)) (1 : k) (B x) = (1 : k) ⊗ₜ[k] B x
  rw [columnLinear_basis]
  rfl

omit [Group G] in
private theorem delta_mul (x y : G) [DecidableEq G] :
    B x * B y = if x = y then B x else 0 := by
  funext z
  by_cases h : z = x
  · subst z
    split <;> simp_all [Pi.basisFun_apply]
  · split <;> simp [Pi.basisFun_apply, Pi.single_apply, h]

/-- Multiplication by a function commutes with every column. -/
theorem column_mul (v : V) :
    column V v ▷ A ≫ (α_ V A A).hom ≫ V ◁ pointwise k G = pointwise k G ≫ column V v := by
  classical
  apply Action.hom_ext
  simp only [Action.comp_hom, Action.associator_hom_hom]
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply ((B).tensorProduct B).ext
  rintro ⟨x,y⟩
  rw [Module.Basis.tensorProduct_apply]
  change ((LinearMap.mul' k (G → k)).lTensor _) ((TensorProduct.assoc k _ _ _)
    (TensorProduct.map (columnLinear V v) LinearMap.id (B x ⊗ₜ[k] B y))) =
    columnLinear V v (B x * B y)
  rw [TensorProduct.map_tmul, columnLinear_basis]
  change V.ρ x v ⊗ₜ[k] (B x * B y) = _
  by_cases e : x = y <;> simp [-Pi.basisFun_apply, delta_mul, e]

/-- At `x`, the row evaluates `ℓ ∘ ρ(x⁻¹)` against the fiber vector. -/
def rowLinear (l : V →ₗ[k] k) : V ⊗[k] (G → k) →ₗ[k] (G → k) :=
  TensorProduct.lift ((LinearMap.mul k (G → k)).comp
    (LinearMap.pi fun x : G => l.comp (V.ρ x⁻¹)))

@[simp] theorem rowLinear_basis (l : V →ₗ[k] k) (v : V) (x : G) :
    rowLinear V l (v ⊗ₜ[k] B x) = l (V.ρ x⁻¹ v) • B x := by
  classical
  funext y
  change l (V.ρ y⁻¹ v) * B x y = l (V.ρ x⁻¹ v) * B x y
  by_cases e : y = x <;> simp [Pi.basisFun_apply, e]

/-- Equivariant coordinate projection on the regular module. -/
def row (l : V →ₗ[k] k) : V ⊗ A ⟶ A where
  hom := InducedCategory.homMk (ModuleCat.ofHom (rowLinear V l))
  comm g := by
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro v f
    change rowLinear V l (TensorProduct.map (V.ρ g) (leftRegular g) (v ⊗ₜ[k] f)) =
      leftRegular g (rowLinear V l (v ⊗ₜ[k] f))
    rw [TensorProduct.map_tmul]
    funext x
    change l (V.ρ x⁻¹ (V.ρ g v)) * f (g⁻¹*x) = l (V.ρ (g⁻¹*x)⁻¹ v) * f (g⁻¹*x)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_inv]

/-- The frame and its dual pair by evaluation `ℓ(v)`. -/
theorem column_row (v : V) (l : V →ₗ[k] k) :
    column V v ≫ row V l = l v • 𝟙 A := by
  apply Action.hom_ext
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply (B).ext
  intro x
  change rowLinear V l (columnLinear V v (B x)) = l v • B x
  rw [columnLinear_basis, rowLinear_basis, Representation.inv_self_apply V.ρ]

/-- The coordinate projections are also `A`-linear. -/
theorem row_mul (l : V →ₗ[k] k) :
    row V l ▷ A ≫ pointwise k G = (α_ V A A).hom ≫ V ◁ pointwise k G ≫ row V l := by
  apply Action.hom_ext
  simp only [Action.comp_hom, Action.associator_hom_hom]
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro t f
  change V ⊗[k] (G → k) at t
  change (G → k) at f
  induction t using TensorProduct.inductionOn with
  | tmul v h =>
    change rowLinear V l (v ⊗ₜ[k] h) * f = rowLinear V l (v ⊗ₜ[k] (h * f))
    funext x
    exact mul_assoc (l (V.ρ x⁻¹ v)) (h x) (f x)
  | add _ _ ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]

/-- Any basis of `V` gives a resolution of the identity on `V ⊗ A`. -/
theorem sum_row_column {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) :
    ∑ i, row V (b.coord i) ≫ column V (b i) = 𝟙 (V ⊗ A) := by
  let ev (t : V ⊗[k] (G → k)) : (V ⊗ A ⟶ V ⊗ A) →+ (V ⊗[k] (G → k)) :=
    { toFun := fun f => f.hom.hom.hom t, map_zero' := rfl, map_add' := by intros; rfl }
  apply Action.hom_ext
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply (b.tensorProduct B).ext
  rintro ⟨j,x⟩
  rw [Module.Basis.tensorProduct_apply]
  let t := b j ⊗ₜ[k] B x
  change ev t (∑ i, row V (b.coord i) ≫ column V (b i)) = t
  rw [map_sum]
  change ∑ i, columnLinear V (b i) (rowLinear V (b.coord i) (b j ⊗ₜ[k] B x)) = t
  simp only [rowLinear_basis, map_smul, columnLinear_basis]
  simp only [TensorProduct.smul_tmul']
  rw [← TensorProduct.sum_tmul]
  simp_rw [← map_smul, ← map_sum]
  change V.ρ x (∑ i, b.repr (V.ρ x⁻¹ (b j)) i • b i) ⊗ₜ[k] B x = t
  rw [b.sum_repr, Representation.self_inv_apply V.ρ]

end CatLib.FiniteGroupRepresentations
