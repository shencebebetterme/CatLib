/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:08:22 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint
public import CatLib.TensorCategory.FiberFunctor
public import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.RingTheory.Coalgebra.GroupLike

/-! # The representing coalgebra of a fiber functor

For a corepresentation `F(X) ≃ Hom(P,X)` with universal element `v ∈ F(P)`,
the tensorator represents `v ⊗ v` by a diagonal `P → P ⊗ P`. Applying `F`
gives a coalgebra on `F(P)`. Its underlying vector space parametrizes
natural endomorphisms of `F` by evaluation at `v`.

See Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, §§5.2–5.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe w u v
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
variable [Preadditive C] [Linear k C] {F : C ⥤ ModuleCat.{w} k}

/-- A linear corepresentation `Hom(P,X) ≃ₗ[k] F(X)`. -/
structure Representative (F : C ⥤ ModuleCat.{w} k) where
  P : C
  e : ∀ X, (P ⟶ X) ≃ₗ[k] F.obj X
  natural : ∀ {X Y} (g : P ⟶ X) (f : X ⟶ Y), e Y (g ≫ f) = (F.map f).hom (e X g)

namespace Representative

section Exists
variable {B : Type*} [Category* B] [Abelian B] [Linear k B] [FiniteAbelianCategory k B]
    (V : B ⥤ ModuleCat.{w} k)

/-- Finite left-exact linear functors on finite abelian categories admit
a corepresentation, with no semisimplicity assumption. -/
theorem exists_of_fiber (h : IsFiberFunctorBase k V) : Nonempty (Representative V) := by
  let := h.linear
  let := h.preservesFiniteLimits
  let := h.finite
  let : V.Additive := Functor.additive_of_preserves_binary_products V
  obtain ⟨P,e,nat⟩ := FiniteLeftAdjoint.vectorFunctor_represented k V
  exact ⟨⟨P,e,nat⟩⟩
end Exists

variable (r : Representative F)

/-- The vector `v ∈ F(P)` corresponding to the identity of `P`. -/
def point : F.obj r.P := r.e r.P (𝟙 r.P)

@[simp] theorem map_point {X : C} (f : r.P ⟶ X) : (F.map f).hom r.point = r.e X f := by
  rw [point, ← r.natural, Category.id_comp]

theorem hom_ext {X : C} {f g : r.P ⟶ X}
    (h : (F.map f).hom r.point = (F.map g).hom r.point) : f = g :=
  (r.e X).injective (by simpa only [r.map_point] using h)

/-- The natural operator corresponding to `z ∈ F(P)` sends a vector
represented by `f : P → X` to `F(f)(z)`. -/
def act (z : F.obj r.P) : F ⟶ F where
  app X := ModuleCat.ofHom ((r.e X).toLinearMap ∘ₗ
    Linear.leftComp k X ((r.e r.P).symm z) ∘ₗ (r.e X).symm.toLinearMap)
  naturality := by
    intro X Y f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change r.e Y ((r.e r.P).symm z ≫ (r.e Y).symm ((F.map f).hom x)) =
      (F.map f).hom (r.e X ((r.e r.P).symm z ≫ (r.e X).symm x))
    obtain ⟨g,rfl⟩ := (r.e X).surjective x
    rw [← r.natural, ← r.natural, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, Category.assoc]

theorem act_apply (z : F.obj r.P) {X : C} (x : F.obj X) :
    ((r.act z).app X).hom x = (F.map ((r.e X).symm x)).hom z := by
  change r.e X ((r.e r.P).symm z ≫ (r.e X).symm x) = _
  rw [r.natural, LinearEquiv.apply_symm_apply]

@[simp] theorem act_point (z : F.obj r.P) : ((r.act z).app r.P).hom r.point = z := by
  rw [act_apply, point, LinearEquiv.symm_apply_apply, F.map_id]
  rfl

theorem act_eq (a : F ⟶ F) : r.act ((a.app r.P).hom r.point) = a := by
  ext X x
  rw [r.act_apply]
  let f := (r.e X).symm x
  have eq := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (a.naturality f)) r.point
  change (a.app X).hom ((F.map f).hom r.point) =
    (F.map f).hom ((a.app r.P).hom r.point) at eq
  rw [r.map_point, show r.e X f = x from LinearEquiv.apply_symm_apply _ _] at eq
  exact eq.symm

section Monoidal
variable [MonoidalCategory C] [F.Monoidal]

/-- The coalgebra object representing the diagonal and tensor unit.
Its structure maps represent `μ(v ⊗ v)` and `ε(1)`. -/
@[instance_reducible] def comonoid : ComonObj r.P where
  counit := (r.e _).symm ((ε F).hom (1 : k))
  comul := (r.e _).symm ((μ F r.P r.P).hom (r.point ⊗ₜ[k] r.point))
  counit_comul := by
    apply r.hom_ext
    rw [Functor.map_comp, ModuleCat.comp_apply, r.map_point, LinearEquiv.apply_symm_apply]
    have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (μ_natural_left F ((r.e _).symm ((ε F).hom (1 : k))) r.P)) (r.point ⊗ₜ[k] r.point)
    have h' := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (left_unitality_inv F r.P)) r.point
    rw [← h']
    refine h.symm.trans ?_
    change (μ F _ _).hom ((F.map _).hom r.point ⊗ₜ[k] r.point) =
      (μ F _ _).hom ((ε F).hom (1 : k) ⊗ₜ[k] r.point)
    rw [r.map_point, LinearEquiv.apply_symm_apply]
  comul_counit := by
    apply r.hom_ext
    rw [Functor.map_comp, ModuleCat.comp_apply, r.map_point, LinearEquiv.apply_symm_apply]
    have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (μ_natural_right F r.P ((r.e _).symm ((ε F).hom (1 : k))))) (r.point ⊗ₜ[k] r.point)
    have h' := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (right_unitality_inv F r.P)) r.point
    rw [← h']
    refine h.symm.trans ?_
    change (μ F _ _).hom (r.point ⊗ₜ[k] (F.map _).hom r.point) =
      (μ F _ _).hom (r.point ⊗ₜ[k] (ε F).hom (1 : k))
    rw [r.map_point, LinearEquiv.apply_symm_apply]
  comul_assoc := by
    apply r.hom_ext
    let d := (r.e _).symm ((μ F r.P r.P).hom (r.point ⊗ₜ[k] r.point))
    have hd : (F.map d).hom r.point = (μ F _ _).hom (r.point ⊗ₜ[k] r.point) := by
      rw [r.map_point, show r.e _ d = _ from LinearEquiv.apply_symm_apply _ _]
    change (F.map (d ≫ r.P ◁ d)).hom r.point =
      (F.map (d ≫ d ▷ r.P ≫ (α_ _ _ _).hom)).hom r.point
    simp only [F.map_comp, ModuleCat.comp_apply, hd]
    have hl := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (μ_natural_left F d r.P))
      (r.point ⊗ₜ[k] r.point)
    have hr := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (μ_natural_right F r.P d))
      (r.point ⊗ₜ[k] r.point)
    change (μ F _ _).hom ((F.map d).hom r.point ⊗ₜ[k] r.point) =
      (F.map (d ▷ r.P)).hom ((μ F _ _).hom (r.point ⊗ₜ[k] r.point)) at hl
    change (μ F _ _).hom (r.point ⊗ₜ[k] (F.map d).hom r.point) =
      (F.map (r.P ◁ d)).hom ((μ F _ _).hom (r.point ⊗ₜ[k] r.point)) at hr
    rw [← hl, ← hr]
    change (μ F _ _).hom (r.point ⊗ₜ[k] (F.map d).hom r.point) =
      (F.map _).hom ((μ F _ _).hom ((F.map d).hom r.point ⊗ₜ[k] r.point))
    rw [hd]
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (Functor.LaxMonoidal.associativity F r.P r.P r.P))
      ((r.point ⊗ₜ[k] r.point) ⊗ₜ[k] r.point)).symm

/-- The representing coalgebra `F(P)` of the monoidal functor. -/
@[instance_reducible] def coalgebra : Coalgebra k (F.obj r.P) := by
  let := r.comonoid
  let := Functor.obj.instComonObj r.P F
  exact (CoalgCat.ofComonObj (F.obj r.P)).instCoalgebra

attribute [local instance] coalgebra

/-- The universal vector is group-like. -/
theorem point_groupLike : IsGroupLikeElem k r.point := by
  constructor
  · change (η F).hom ((F.map ((r.e _).symm ((ε F).hom (1 : k)))).hom r.point) = 1
    rw [r.map_point, LinearEquiv.apply_symm_apply]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (Functor.Monoidal.ε_η F)) (1 : k)
  · change (δ F _ _).hom ((F.map ((r.e _).symm
      ((μ F r.P r.P).hom (r.point ⊗ₜ[k] r.point)))).hom r.point) = _
    rw [r.map_point, LinearEquiv.apply_symm_apply]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (Functor.Monoidal.μ_δ F _ _))
      (r.point ⊗ₜ[k] r.point)

end Monoidal
end Representative
end CatLib.Tannaka
