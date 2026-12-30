/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:28:57 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.FunctionAlgebra
public import CatLib.Models.FiniteGroupRepresentations
public import CatLib.HopfAlgebra.FiniteDualCoalgebra

/-! # Separability and the Galois map of the regular algebra

Write `A = Fun(G,k)`. The canonical map `A ⊗ A → ⨁ g : G, A` restricts
a function on `G × G` to each graph `x ↦ (x,xg)`. Extension by zero on
the graph at `g = 1` splits multiplication as a bimodule morphism.
Both conclusions hold in arbitrary characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory Limits TannakaDuality.FiniteGroup
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable (k G : Type u) [Field k] [Group G]

namespace FiniteAction
variable (X : Type u) [Finite X]
local notation "B" => Pi.basisFun k X

/-- Extension by zero from the graph of an endomorphism of a finite set. -/
def graphLinear (f : X → X) : (X → k) →ₗ[k] (X → k) ⊗[k] (X → k) :=
  (B).constr k (fun x => B x ⊗ₜ[k] B (f x))

@[simp] theorem graphLinear_basis (f : X → X) (x : X) :
    graphLinear k X f (B x) = B x ⊗ₜ[k] B (f x) := (B).constr_basis k _ _

private theorem basis_mul (x y : X) [DecidableEq X] :
    B x * B y = if x = y then B x else 0 := by
  funext z
  by_cases h : z = x
  · subst z
    split <;> simp_all [Pi.basisFun_apply]
  · split <;> simp [Pi.basisFun_apply, Pi.single_apply, h]

variable [MulAction G X]
local notation "A" => Mon.X (algebra k G X)

theorem permutation_basis (s : G) (x : X) : permutation k G X s (B x) = B (s • x) := by
  classical
  funext y
  simp [Pi.basisFun_apply, Pi.single_apply, inv_smul_eq_iff]

/-- Equivariance of graph extension for the diagonal action. -/
def graph (f : X → X) (h : ∀ g : G, ∀ x, f (g • x) = g • f x) : A ⟶ A ⊗ A where
  hom := InducedCategory.homMk (ModuleCat.ofHom (graphLinear k X f))
  comm s := by
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply (B).ext
    intro x
    change graphLinear k X f (permutation k G X s (B x)) =
      TensorProduct.map (permutation k G X s) (permutation k G X s) (graphLinear k X f (B x))
    rw [permutation_basis, graphLinear_basis, graphLinear_basis, TensorProduct.map_tmul,
      permutation_basis, permutation_basis, h]

/-- The diagonal graph `δₓ ↦ δₓ ⊗ δₓ` is a bimodule section of the product. -/
theorem separable : IsSeparableAlgebraObject A := by
  classical
  refine ⟨graph k G X id (fun _ _ => rfl), ⟨?_, ?_⟩, ?_⟩
  · apply Action.hom_ext
    simp only [Action.comp_hom, Action.associator_inv_hom]
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply ((B).tensorProduct B).ext
    rintro ⟨x,y⟩
    rw [Module.Basis.tensorProduct_apply]
    change graphLinear k X id (B x * B y) =
      ((LinearMap.mul' k (X → k)).rTensor _) ((TensorProduct.assoc k _ _ _).symm
        (B x ⊗ₜ[k] graphLinear k X id (B y)))
    by_cases h : x = y <;> simp [-Pi.basisFun_apply, basis_mul, h]
  · apply Action.hom_ext
    simp only [Action.comp_hom, Action.associator_hom_hom]
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply ((B).tensorProduct B).ext
    rintro ⟨x,y⟩
    rw [Module.Basis.tensorProduct_apply]
    change graphLinear k X id (B x * B y) =
      ((LinearMap.mul' k (X → k)).lTensor _) ((TensorProduct.assoc k _ _ _)
        (graphLinear k X id (B x) ⊗ₜ[k] B y))
    by_cases h : x = y <;> simp [-Pi.basisFun_apply, basis_mul, h]
  · apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply (B).ext
    intro x
    change LinearMap.mul' k (X → k) (graphLinear k X id (B x)) = B x
    simp [-Pi.basisFun_apply, basis_mul]

end FiniteAction

variable [Finite G]
local notation "A" => Mon.X (functionAlgebra k G)
local notation "B" => Pi.basisFun k G

/-- Extension by zero from the graph `x ↦ (x,xg)`,
given on basis vectors by `δₓ ↦ δₓ ⊗ δ₍ₓg₎`. -/
def graphLinear (g : G) : (G → k) →ₗ[k] (G → k) ⊗[k] (G → k) :=
  FiniteAction.graphLinear k G (· * g)

@[simp] theorem graphLinear_basis (g x : G) :
    graphLinear k G g (B x) = B x ⊗ₜ[k] B (x*g) :=
  FiniteAction.graphLinear_basis k G (· * g) x

theorem leftRegular_basis (s x : G) : leftRegular s (B x) = B (s*x) :=
  FiniteAction.permutation_basis k G G s x

/-- The graph embeddings are equivariant for the diagonal left action. -/
def graph (g : G) : A ⟶ A ⊗ A :=
  FiniteAction.graph k G G (· * g) (fun s x => mul_assoc s x g)

theorem functionAlgebra_separable : IsSeparableAlgebraObject A :=
  FiniteAction.separable k G G

/-- The `g`-component of the Galois map, `f ⊗ h ↦ (x ↦ f(x) h(xg))`. -/
def restrictGraph (g : G) : A ⊗ A ⟶ A :=
  A ◁ (rightTranslation k G g).asHom.hom ≫ MonObj.mul (X := A)

theorem graph_restrict (g h : G) [DecidableEq G] :
    graph k G g ≫ restrictGraph k G h = if g = h then 𝟙 A else 0 := by
  apply Action.hom_ext
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply (B).ext
  intro x
  have val : (restrictGraph k G h).hom.hom.hom (graphLinear k G g (B x)) =
      B x * rightRegular h (B (x*g)) := by rw [graphLinear_basis]; rfl
  change (restrictGraph k G h).hom.hom.hom (graphLinear k G g (B x)) = _
  rw [val]
  split
  · next e =>
      change B x * rightRegular h (B (x*g)) = B x
      funext y
      by_cases hy : y = x <;> simp [Pi.basisFun_apply, hy, e]
  · next ne =>
      change B x * rightRegular h (B (x*g)) = 0
      funext y
      by_cases hy : y = x <;> simp [Pi.basisFun_apply, Pi.single_apply, hy, Ne.symm ne]

theorem restrictGraph_eval (x y : G) (z : (G → k) ⊗[k] (G → k)) :
    ((restrictGraph k G (x⁻¹*y)).hom.hom.hom z : G → k) x =
      FiniteDual.pair (LinearMap.proj x) (LinearMap.proj y) z := by
  induction z with
  | tmul a b =>
    change a x * b (x*(x⁻¹*y)) = a x * b y
    rw [mul_inv_cancel_left]
  | add a b ha hb =>
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) ha hb

section Galois
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The graphs of right translations partition `G × G`. Equivariantly,
`A ⊗ A ≅ ⨁ g : G, A` by `f ⊗ h ↦ (f · R_g(h))_g`. -/
theorem functionAlgebra_galois :
    IsIso (biproduct.lift (f := fun _ : G => A)
      (fun g => A ◁ (rightTranslation k G g).asHom.hom ≫ MonObj.mul (X := A))) := by
  classical
  let V := fun _ : G => A
  let L := biproduct.lift (f := V) (restrictGraph k G)
  have split : IsSplitEpi L := by
    refine IsSplitEpi.mk' ⟨biproduct.desc (f := V) (graph k G), ?_⟩
    apply biproduct.hom_ext'
    intro g
    apply biproduct.hom_ext
    intro h
    simp only [L, biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π,
      graph_restrict, Category.comp_id]
    by_cases e : g = h
    · subst h
      simp [V]
    · simp [e, biproduct.ι_π_ne V e]
  have mono : Mono L := by
    constructor
    intro X a b he
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    have sep (a b : G → k) (h : ∀ x, a x = b x) := funext h
    apply FiniteDual.tensor_ext (V := G → k) (W := G → k)
      (fun x => LinearMap.proj x) (fun y => LinearMap.proj y) sep sep
    intro x y
    rw [← restrictGraph_eval, ← restrictGraph_eval]
    have e := congrArg (· ≫ biproduct.π V (x⁻¹*y)) he
    simp only [L, Category.assoc, biproduct.lift_π] at e
    exact congrArg (fun f => (f.hom.hom.hom v : G → k) x) e
  exact isIso_of_mono_of_isSplitEpi L
end Galois

end CatLib.FiniteGroupRepresentations
