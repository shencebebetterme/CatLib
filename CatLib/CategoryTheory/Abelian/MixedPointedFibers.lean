/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:09:34 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.PointedColimit

/-! # Maps between vector-space functors, tested at pointed fibers

The ind-object in EGNO §1.10 has a useful asymmetric version. Over a
pointed fiber `(X,x)` of F, take the dual of G(X). Compatibility of a
linear functional on this filtered colimit gives a natural transformation
`F ⟶ G`. Left exactness of F supplies common pointed refinements.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits Opposite Module
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C]
    (F G : C ⥤ ModuleCat.{u} k)

/-- Covectors on G indexed by vectors in F, with pullback along maps of pointed objects. -/
def mixedDual : (points F).Elementsᵒᵖ ⥤ ModuleCat.{u} k where
  obj X := ModuleCat.of k (Dual k (G.obj X.unop.obj))
  map f := ModuleCat.ofHom (G.map f.unop.hom).hom.dualMap
  map_id X := by
    ext φ x
    change φ ((G.map (𝟙 X.unop.obj)).hom x) = φ x
    simp
  map_comp {X Y Z} f g := by
    ext φ x
    change φ ((G.map (g.unop.hom ≫ f.unop.hom)).hom x) =
      φ ((G.map f.unop.hom).hom ((G.map g.unop.hom).hom x))
    rw [G.map_comp]
    rfl

theorem hasMixedColimit [EssentiallySmall.{u} C] : HasColimit (mixedDual F G) := by
  have := hasColimitsOfShape_of_essentiallySmall.{u} (points F).Elementsᵒᵖ (ModuleCat.{u} k)
  infer_instance

variable [HasColimit (mixedDual F G)]
abbrev Mixed := colimit (mixedDual F G)

/-- Matrix coefficient with covector and vector from different functors. -/
def mixedCoeff (X : C) (x : F.obj X) : Dual k (G.obj X) →ₗ[k] Mixed F G :=
  (colimit.ι (mixedDual F G) (op ((points F).elementsMk X x))).hom

theorem mixedCoeff_map {X Y : C} (f : X ⟶ Y) (x : F.obj X) (φ : Dual k (G.obj Y)) :
    mixedCoeff F G Y ((F.map f).hom x) φ =
      mixedCoeff F G X x ((G.map f).hom.dualMap φ) := by
  let a : (points F).elementsMk X x ⟶ (points F).elementsMk Y ((F.map f).hom x) :=
    Functor.Elements.homMk f rfl
  exact (congrArg (fun p => p.hom φ) (colimit.w (mixedDual F G) a.op)).symm

variable [HasFiniteLimits C] [PreservesFiniteLimits F]

/-- A relation at a single pointed fiber vanishes after one refinement. -/
theorem mixedCoeff_vanish [EssentiallySmall.{u} C]
    (X : C) (x : F.obj X) (φ : Dual k (G.obj X)) (zero : mixedCoeff F G X x φ = 0) :
    ∃ (Z : C) (z : F.obj Z) (f : Z ⟶ X),
      (F.map f).hom z = x ∧ (G.map f).hom.dualMap φ = 0 := by
  let := Functor.isCofiltered_elements (points F)
  let e := equivSmallModel.{u} (points F).Elementsᵒᵖ
  let := IsFiltered.of_equivalence e
  let := preservesColimitsOfShape_of_equiv e.symm (forget (ModuleCat.{u} k))
  have he : mixedCoeff F G X x φ = mixedCoeff F G X x 0 := zero.trans (map_zero _).symm
  let i := op ((points F).elementsMk X x)
  have hc := isColimitOfPreserves (forget (ModuleCat k)) (colimit.isColimit (mixedDual F G))
  obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc (i := i) φ 0).mp he
  exact ⟨j.unop.obj, j.unop.val, f.unop.hom, f.unop.map_val,
    hf.trans (map_zero (G.map f.unop.hom).hom.dualMap)⟩

variable [Preadditive C] [Linear k C] [F.Additive] [F.Linear k] [G.Additive] [G.Linear k]

/-- The coefficient is linear also in the vector argument. -/
def mixedPairing (X : C) : F.obj X →ₗ[k] Dual k (G.obj X) →ₗ[k] Mixed F G where
  toFun := mixedCoeff F G X
  map_add' x y := by
    apply LinearMap.ext
    intro φ
    obtain ⟨Z,z,f,g,rfl,rfl⟩ := common_point F x y
    have e : (F.map (f + g)).hom z = (F.map f).hom z + (F.map g).hom z := by
      rw [F.map_add]
      rfl
    rw [← e, mixedCoeff_map, LinearMap.add_apply, mixedCoeff_map, mixedCoeff_map, G.map_add,
      ← map_add]
    apply congrArg (mixedCoeff F G Z z)
    exact LinearMap.ext fun v => map_add φ ((G.map f).hom v) ((G.map g).hom v)
  map_smul' t x := by
    apply LinearMap.ext
    intro φ
    have e : (F.map (t • 𝟙 X)).hom x = t • x := by
      rw [F.map_smul, F.map_id]
      rfl
    rw [← e, mixedCoeff_map, G.map_smul, G.map_id, RingHom.id_apply, LinearMap.smul_apply,
      ← map_smul]
    apply congrArg (mixedCoeff F G X x)
    exact LinearMap.ext fun v => map_smul φ t v

variable [∀ X, FiniteDimensional k (G.obj X)] (l : Dual k (Mixed F G))

/-- Evaluate the functional on each pointed fiber and use finite-dimensional reflexivity. -/
def mixedComponent (X : C) : F.obj X ⟶ G.obj X :=
  ModuleCat.ofHom ((Module.evalEquiv k (G.obj X)).symm.toLinearMap.comp
    ((LinearMap.compRight k l).comp (mixedPairing F G X)))

theorem mixedComponent_apply (X : C) (φ : Dual k (G.obj X)) (x : F.obj X) :
    φ ((mixedComponent F G l X).hom x) = l (mixedCoeff F G X x φ) :=
  Module.apply_evalEquiv_symm_apply _ _ _ _

/-- A single functional gives a natural family of maps on all objects. -/
def mixedTransformation : F ⟶ G where
  app := mixedComponent F G l
  naturality X Y f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (Module.evalEquiv k (G.obj Y)).injective
    apply LinearMap.ext
    intro φ
    change φ ((mixedComponent F G l Y).hom ((F.map f).hom x)) =
      (G.map f).hom.dualMap φ ((mixedComponent F G l X).hom x)
    rw [mixedComponent_apply, mixedComponent_apply, mixedCoeff_map]

end CatLib.MatrixCoefficient
