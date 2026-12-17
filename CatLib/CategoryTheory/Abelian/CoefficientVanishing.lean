/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:15:28 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.MatrixCoefficientCoend
public import Mathlib.CategoryTheory.Functor.TypeValuedFlat
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-! # When does a matrix coefficient vanish?

For EGNO 1.10.1 we use the filtered presentation of the ind-object representing
the dual fiber functor. A covector at a pointed fiber (X, x) vanishes in this
presentation precisely when it already vanishes after pulling back along some
map carrying a chosen vector to x. This gives a finite witness for a relation
in the coend, even if the category has infinitely many simple objects.
-/

@[expose] public section
noncomputable section

namespace CatLib.MatrixCoefficient
open CategoryTheory Limits Opposite Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{u} k)

abbrev points := F ⋙ forget (ModuleCat k)

/-- Covectors indexed by a fiber together with a chosen vector. -/
def pointedDual : (points F).Elementsᵒᵖ ⥤ ModuleCat.{u} k where
  obj X := ModuleCat.of k (Dual k (F.obj X.unop.obj))
  map f := ModuleCat.ofHom (F.map f.unop.hom).hom.dualMap
  map_id X := by
    ext φ x
    change φ ((F.map (𝟙 X.unop.obj)).hom x) = φ x
    simp
  map_comp {X Y Z} f g := by
    ext φ x
    change φ ((F.map (g.unop.hom ≫ f.unop.hom)).hom x) =
      φ ((F.map f.unop.hom).hom ((F.map g.unop.hom).hom x))
    rw [F.map_comp]
    rfl

variable [HasColimit (pointedDual F)]
abbrev pointedColimit : ModuleCat.{u} k := colimit (pointedDual F)

/-- The class of a covector based at x. -/
def atPoint (X : C) (x : F.obj X) : Dual k (F.obj X) →ₗ[k] pointedColimit F :=
  (colimit.ι (pointedDual F) (op ((points F).elementsMk X x))).hom

theorem atPoint_map {X Y : C} (f : X ⟶ Y) (x : F.obj X) (φ : Dual k (F.obj Y)) :
    atPoint F Y ((F.map f).hom x) φ = atPoint F X x ((F.map f).hom.dualMap φ) := by
  let a : (points F).elementsMk X x ⟶ (points F).elementsMk Y ((F.map f).hom x) :=
    Functor.Elements.homMk f rfl
  have h := congrArg (fun p => p.hom φ) (colimit.w (pointedDual F) a.op)
  exact h.symm

variable [HasFiniteLimits C] [PreservesFiniteLimits F]

omit [HasColimit (pointedDual F)] in
/-- Left exactness lets us work over one pointed fiber at a time. -/
theorem common_point {X Y : C} (x : F.obj X) (y : F.obj Y) :
    ∃ (Z : C) (z : F.obj Z) (f : Z ⟶ X) (g : Z ⟶ Y),
      (F.map f).hom z = x ∧ (F.map g).hom z = y := by
  let := Functor.isCofiltered_elements (points F)
  obtain ⟨Z, f, g, _⟩ := IsCofilteredOrEmpty.cone_objs
    ((points F).elementsMk X x) ((points F).elementsMk Y y)
  exact ⟨Z.obj, Z.val, f.hom, g.hom, f.map_val, g.map_val⟩

variable [Preadditive C] [Linear k C] [F.Additive] [F.Linear k]

/-- A covector at a varying point is linear in that point. -/
def pointPairing (X : C) : Dual k (F.obj X) →ₗ[k] F.obj X →ₗ[k] pointedColimit F where
  toFun φ :=
    { toFun := fun x => atPoint F X x φ
      map_add' := by
        intro x y
        obtain ⟨Z, z, f, g, rfl, rfl⟩ := common_point F x y
        have e : (F.map (f + g)).hom z = (F.map f).hom z + (F.map g).hom z := by
          rw [F.map_add]
          rfl
        rw [← e, atPoint_map, atPoint_map, atPoint_map, F.map_add]
        rw [← map_add]
        apply congrArg (atPoint F Z z)
        apply LinearMap.ext
        intro v
        exact map_add φ ((F.map f).hom v) ((F.map g).hom v)
      map_smul' := by
        intro t x
        have e : (F.map (t • 𝟙 X)).hom x = t • x := by
          rw [F.map_smul, F.map_id]
          rfl
        rw [← e, atPoint_map, F.map_smul, F.map_id, RingHom.id_apply]
        rw [← map_smul]
        apply congrArg (atPoint F X x)
        apply LinearMap.ext
        intro v
        exact map_smul φ t v }
  map_add' φ ψ := by
    apply LinearMap.ext
    intro x
    exact map_add (atPoint F X x) φ ψ
  map_smul' t φ := by
    apply LinearMap.ext
    intro x
    exact map_smul (atPoint F X x) t φ

variable [HasCoend (bifunctor F)]

/-- Read coend coefficients in the filtered colimit of pointed duals. -/
def toPointedDual : Coend F →ₗ[k] pointedColimit F :=
  (coend.desc (F := bifunctor F)
    (fun X => ModuleCat.ofHom (TensorProduct.lift (pointPairing F X))) (by
      intro X Y f
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro φ x
      exact (atPoint_map F f x φ).symm)).hom

@[simp] theorem toPointedDual_coeff (X : C) (φ : Dual k (F.obj X)) (x : F.obj X) :
    toPointedDual F (coeff F X φ x) = atPoint F X x φ := by
  unfold toPointedDual coeff
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, coend.ι_desc]
  rfl

variable [PreservesColimit (pointedDual F) (forget (ModuleCat k))]

/-- Vanishing can always be witnessed by a single pointed pullback of a covector. -/
theorem coeff_eq_zero_iff (X : C) (φ : Dual k (F.obj X)) (x : F.obj X) :
    coeff F X φ x = 0 ↔ ∃ (Z : C) (z : F.obj Z) (f : Z ⟶ X),
      (F.map f).hom z = x ∧ (F.map f).hom.dualMap φ = 0 := by
  constructor
  · intro h
    let := Functor.isCofiltered_elements (points F)
    have he : atPoint F X x φ = atPoint F X x 0 := by
      rw [← toPointedDual_coeff, h, map_zero, map_zero]
    let i := op ((points F).elementsMk X x)
    have hc := isColimitOfPreserves (forget (ModuleCat k)) (colimit.isColimit (pointedDual F))
    obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc (i := i) φ 0).mp he
    refine ⟨j.unop.obj, j.unop.val, f.unop.hom, f.unop.map_val, ?_⟩
    exact hf.trans (map_zero (F.map f.unop.hom).hom.dualMap)
  · rintro ⟨Z, z, f, rfl, h⟩
    rw [← relation, h]
    simp [coeff]

end CatLib.MatrixCoefficient
