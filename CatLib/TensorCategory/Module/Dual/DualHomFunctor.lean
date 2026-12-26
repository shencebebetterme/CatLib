/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The functors of dual morphism spaces on a finite linear abelian category, and a criterion for
semisimplicity.
-/
public import CatLib.CategoryTheory.Abelian.SeriesCriteria
public import CatLib.CategoryTheory.Abelian.FiniteModules.Presentation
public import CatLib.TensorCategory.DeligneTensor
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
/-! # Dual morphism spaces and a criterion for semisimplicity -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits

universe w u

section DualHom

variable (k : Type w) [Field k] {P : Type u} [Category.{w} P] [Preadditive P] [Linear k P]

/-- The functor `x ↦ Hom(x, p)^*` from a `k`-linear category to the vector spaces over `k`: a
morphism `f : x ⟶ y` acts on a linear form `ξ` on `Hom(x, p)` by `(f ξ)(g) = ξ(f ≫ g)`. -/
def dualHomModule (p : P) : P ⥤ ModuleCat.{w} k where
  obj x := ModuleCat.of k (Module.Dual k (x ⟶ p))
  map {x y} f := ModuleCat.ofHom (Linear.leftComp k p f).dualMap
  map_id x := ModuleCat.hom_ext (LinearMap.ext fun ξ => LinearMap.ext fun g => by
    change ξ (𝟙 x ≫ g) = ξ g
    rw [Category.id_comp])
  map_comp {x y z} f g := ModuleCat.hom_ext (LinearMap.ext fun ξ => LinearMap.ext fun h => by
    change ξ ((f ≫ g) ≫ h) = ξ (f ≫ g ≫ h)
    rw [Category.assoc])

variable [∀ x y : P, Module.Finite k (x ⟶ y)]

/-- The functor `x ↦ Hom(x, p)^*` from a `k`-linear category with finite-dimensional morphism
spaces to the finite-dimensional vector spaces over `k`. -/
def dualHom (p : P) : P ⥤ FGModuleCat.{w} k :=
  ObjectProperty.lift _ (dualHomModule k p) fun x =>
    (inferInstance : Module.Finite k (Module.Dual k (x ⟶ p)))

/-- A morphism `f : p ⟶ q` gives a natural transformation from `x ↦ Hom(x, q)^*` to
`x ↦ Hom(x, p)^*`: a linear form `ξ` on `Hom(x, q)` goes to the linear form `u ↦ ξ(u ≫ f)` on
`Hom(x, p)`. -/
def dualHomMap {p q : P} (f : p ⟶ q) : dualHom k q ⟶ dualHom k p where
  app x := FGModuleCat.ofHom (Linear.rightComp k x f).dualMap
  naturality {x y} u := FGModuleCat.hom_ext (LinearMap.ext
    fun (ξ : Module.Dual k (x ⟶ q)) => LinearMap.ext fun (v : y ⟶ p) => by
      change ξ (u ≫ v ≫ f) = ξ ((u ≫ v) ≫ f)
      rw [Category.assoc])

/-- The linear map underlying a component of `dualHomMap k f` is the transpose of composition
with `f`. -/
theorem dualHomMap_app_hom {p q : P} (f : p ⟶ q) (x : P) :
    ((dualHomMap k f).app x).hom.hom = (Linear.rightComp k x f).dualMap :=
  rfl

/-- The natural transformation of the identity morphism is the identity. -/
theorem dualHomMap_id (p : P) : dualHomMap k (𝟙 p) = 𝟙 (dualHom k p) := by
  ext x : 2
  refine FGModuleCat.hom_ext (LinearMap.ext fun (ξ : Module.Dual k (x ⟶ p)) =>
    LinearMap.ext fun (u : x ⟶ p) => ?_)
  change ξ (u ≫ 𝟙 p) = ξ u
  rw [Category.comp_id]

/-- The natural transformation of a composite is the composite in the other order. -/
theorem dualHomMap_comp {p q r : P} (f : p ⟶ q) (g : q ⟶ r) :
    dualHomMap k (f ≫ g) = dualHomMap k g ≫ dualHomMap k f := by
  ext x : 2
  refine FGModuleCat.hom_ext (LinearMap.ext fun (ξ : Module.Dual k (x ⟶ r)) =>
    LinearMap.ext fun (u : x ⟶ p) => ?_)
  change ξ (u ≫ f ≫ g) = ξ ((u ≫ f) ≫ g)
  rw [Category.assoc]

/-- Every natural transformation from `x ↦ Hom(x, q)^*` to `x ↦ Hom(x, p)^*` comes from a
morphism `p ⟶ q`: its component at `p` gives a linear form on `Hom(p, q)^*`, evaluation at the
identity of `p`, which is the evaluation at a morphism `f : p ⟶ q` because `Hom(p, q)` is finite
dimensional; by naturality the transformation is that of `f`. -/
theorem exists_dualHomMap_eq {p q : P} (θ : dualHom k q ⟶ dualHom k p) :
    ∃ f : p ⟶ q, dualHomMap k f = θ := by
  let τ : ∀ x : P, Module.Dual k (x ⟶ q) →ₗ[k] Module.Dual k (x ⟶ p) := fun x => (θ.app x).hom.hom
  have hnat : ∀ {x y : P} (u : x ⟶ y) (ξ : Module.Dual k (x ⟶ q)),
      τ y ((Linear.leftComp k q u).dualMap ξ) = (Linear.leftComp k p u).dualMap (τ x ξ) := by
    intro x y u ξ
    exact congrArg (fun m : (dualHom k q).obj x ⟶ (dualHom k p).obj y => m.hom.hom ξ)
      (θ.naturality u)
  let Φ : Module.Dual k (Module.Dual k (p ⟶ q)) :=
    (Module.Dual.eval k (p ⟶ p) (𝟙 p)).comp (τ p)
  refine ⟨(Module.evalEquiv k (p ⟶ q)).symm Φ, ?_⟩
  ext x : 2
  refine FGModuleCat.hom_ext (LinearMap.ext fun (ξ : Module.Dual k (x ⟶ q)) =>
    LinearMap.ext fun (u : x ⟶ p) => ?_)
  change ξ (u ≫ (Module.evalEquiv k (p ⟶ q)).symm Φ) = τ x ξ u
  have h1 : ((Linear.leftComp k q u).dualMap ξ) ((Module.evalEquiv k (p ⟶ q)).symm Φ) =
      Φ ((Linear.leftComp k q u).dualMap ξ) :=
    Module.apply_evalEquiv_symm_apply k (p ⟶ q) _ _
  have h2 : Φ ((Linear.leftComp k q u).dualMap ξ) = τ x ξ (u ≫ 𝟙 p) := by
    change τ p ((Linear.leftComp k q u).dualMap ξ) (𝟙 p) = _
    rw [hnat u ξ]
    rfl
  rw [Category.comp_id] at h2
  exact h1.trans h2

end DualHom

end CatLib.TensorCategory
