/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:13:57 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteEilenbergWatts
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.RingTheory.Noetherian.Basic

/-! # Tensor representability and right adjoints (EGNO 1.8.9)

For finite-dimensional algebras the regular module is a projective separator
with finite-dimensional Hom spaces. Thus the right-exact functors in
Eilenberg–Watts have right adjoints. The same argument applies to any
finite-dimensional target algebra, including the ground field.
-/

@[expose] public section
noncomputable section

namespace CatLib.FiniteEilenbergWatts

open CategoryTheory Limits
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u v w
variable (k : Type w) [Field k] {A : Type u} [Ring A] [Algebra k A]

/-- Central scalar multiplication agrees with the linear category structure. -/
theorem scalar_eq_smul_id (X : FGModuleCat.{u} A) (t : k) :
    scalar k X t = t • 𝟙 X := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact IsScalarTower.algebraMap_smul A t x

/-- A-linear maps are a subspace of the underlying k-linear maps. -/
theorem hom_finite [FiniteDimensional k A] (X Y : FGModuleCat.{u} A) :
    FiniteDimensional k (X ⟶ Y) := by
  have : FiniteDimensional k X.obj := Module.Finite.trans A X.obj
  have : FiniteDimensional k Y.obj := Module.Finite.trans A Y.obj
  let l : (X ⟶ Y) →ₗ[k] (X.obj →ₗ[k] Y.obj) :=
    { toFun := fun f => f.hom.hom.restrictScalars k
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  apply FiniteDimensional.of_injective l
  intro f g h
  exact FGModuleCat.hom_ext (LinearMap.ext (fun x => LinearMap.congr_fun h x))

omit [Algebra k A] in
/-- Maps from the regular module test equality on every element. -/
theorem regular_isSeparator : IsSeparator (regular A) := by
  rw [isSeparator_def]
  intro X Y f g h
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (element Y).injective
  rw [← element_comp, ← element_comp]
  exact h (element X x)

variable [FiniteDimensional k A] {B : Type v} [Ring B] [Algebra k B] [FiniteDimensional k B]

/-- EGNO 1.8.9, with any finite-dimensional target algebra. A right adjoint
is supplied by representing the presheaves `Hom(F(-),Y)` on the source. -/
theorem tensorRepresentable_iff_isLeftAdjoint
    (F : FGModuleCat.{u} A ⥤ FGModuleCat.{v} B) [F.Additive] [F.Linear k] :
    letI : IsNoetherianRing A := IsNoetherianRing.of_finite k A
    letI : IsNoetherianRing B := IsNoetherianRing.of_finite k B
    TensorRepresentable F k ↔ F.IsLeftAdjoint := by
  have : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have : IsNoetherianRing B := IsNoetherianRing.of_finite k B
  have linear (t : k) : F.map (scalar k (regular A) t) = scalar k (F.obj (regular A)) t := by
    rw [scalar_eq_smul_id, scalar_eq_smul_id, F.map_smul, F.map_id]
  rw [tensorRepresentable_iff F k linear]
  constructor
  · intro hex
    have : Projective (regular A) := regular_projective A
    have : ∀ X Y : FGModuleCat.{u} A, FiniteDimensional k (X ⟶ Y) := hom_finite k
    apply Functor.isLeftAdjoint_of_rightAdjointObjIsDefined_eq_top
    funext Y
    apply propext
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have := hom_finite k (F.obj (regular A)) Y
    obtain ⟨T, ⟨h⟩⟩ := FiniteRightAdjoint.representable_of_separator k F (regular A)
      regular_isSeparator Y
    exact h.isRepresentable
  · intro h
    infer_instance

end CatLib.FiniteEilenbergWatts
