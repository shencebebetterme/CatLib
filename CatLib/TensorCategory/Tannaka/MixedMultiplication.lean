/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:36:36 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.MixedPointedFibers
public import CatLib.TensorCategory.CoendReconstruction.Algebra

/-! # Multiplication on the mixed coend

The filtered colimit over `(X,x)` already identifies covectors pulled back
along pointed arrows. Thus we can define multiplication by descending
a tensor of covectors twice. The vector and covector identities come from
the ordinary coend construction, applied to the two functors separately.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient.Mixed
open CategoryTheory Limits Opposite MonoidalCategory Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C]
  (F G : C ⥤ ModuleCat.{u} k) [HasColimit (mixedDual F G)]

section
variable {W : Type u} [AddCommGroup W] [Module k W]
  (g : ∀ (X : C), F.obj X → Dual k (G.obj X) →ₗ[k] W)
  (h : ∀ (X Y : C) (f : X ⟶ Y) (x : F.obj X) (φ : Dual k (G.obj Y)),
    g Y ((F.map f).hom x) φ = g X x ((G.map f).hom.dualMap φ))

/-- A compatible family of maps on covectors of pointed fibers. -/
def cocone : Cocone (mixedDual F G) where
  pt := ModuleCat.of k W
  ι := {
    app := fun i => ModuleCat.ofHom (g i.unop.obj i.unop.val)
    naturality := by
      intro i j f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro φ
      have e : (F.map f.unop.hom).hom j.unop.val = i.unop.val := f.unop.map_val
      change g j.unop.obj j.unop.val ((G.map f.unop.hom).hom.dualMap φ) =
        g i.unop.obj i.unop.val φ
      rw [← h, e] }

/-- Descent to a linear map on the mixed coend. -/
def lift : Mixed F G →ₗ[k] W := (colimit.desc _ (cocone F G g h)).hom

@[simp] theorem lift_coeff (X : C) (x : F.obj X) (φ : Dual k (G.obj X)) :
    lift F G g h (mixedCoeff F G X x φ) = g X x φ :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (colimit.ι_desc (cocone F G g h) (op ((points F).elementsMk X x)))) φ

theorem ext {f g : Mixed F G →ₗ[k] W}
    (h : ∀ X x φ, f (mixedCoeff F G X x φ) = g (mixedCoeff F G X x φ)) : f = g := by
  have e : ModuleCat.ofHom f = ModuleCat.ofHom g := by
    apply colimit.hom_ext
    intro i
    exact ModuleCat.hom_ext (LinearMap.ext (h i.unop.obj i.unop.val))
  exact congrArg ModuleCat.Hom.hom e

end

/-- Every element is a single coefficient, by filteredness. -/
theorem exists_coeff [EssentiallySmall.{u} C] [HasFiniteLimits C] [PreservesFiniteLimits F]
    (a : Mixed F G) : ∃ X x φ, mixedCoeff F G X x φ = a := by
  let := Functor.isCofiltered_elements (points F)
  let e := equivSmallModel.{u} (points F).Elementsᵒᵖ
  let := IsFiltered.of_equivalence e
  let := preservesColimitsOfShape_of_equiv e.symm (forget (ModuleCat.{u} k))
  have hc := isColimitOfPreserves (forget (ModuleCat k)) (colimit.isColimit (mixedDual F G))
  obtain ⟨i,φ,hφ⟩ := Types.jointly_surjective_of_isColimit hc a
  exact ⟨i.unop.obj,i.unop.val,φ,hφ⟩

variable [MonoidalCategory C] [F.Monoidal] [G.Monoidal]

/-- Multiplication by a fixed coefficient. -/
def mulBy (X : C) (x : F.obj X) (φ : Dual k (G.obj X)) : Mixed F G →ₗ[k] Mixed F G :=
  lift F G (fun Y y =>
    (mixedCoeff F G (X ⊗ Y) (tensorVector F X Y x y)).comp (tensorForm G X Y φ))
    (by
      intro Y Y' f y ψ
      simp only [LinearMap.comp_apply, ← tensorForm_natural_right, ← tensorVector_natural_right,
        mixedCoeff_map])

@[simp] theorem mulBy_coeff (X Y : C) (x : F.obj X) (y : F.obj Y)
    (φ : Dual k (G.obj X)) (ψ : Dual k (G.obj Y)) :
    mulBy F G X x φ (mixedCoeff F G Y y ψ) =
      mixedCoeff F G (X ⊗ Y) (tensorVector F X Y x y) (tensorForm G X Y φ ψ) := by
  simp only [mulBy, lift_coeff]
  rfl

/-- The bilinear multiplication of mixed coefficients. -/
def multiplication : Mixed F G →ₗ[k] Mixed F G →ₗ[k] Mixed F G :=
  lift F G (fun X x => {
    toFun := mulBy F G X x
    map_add' := by intros; apply ext F G; intros; simp
    map_smul' := by intros; apply ext F G; intros; simp })
    (by
      intro X X' f x φ
      apply ext F G
      intro Y y ψ
      simp only [LinearMap.coe_mk, AddHom.coe_mk, mulBy_coeff,
        ← tensorForm_natural_left, ← tensorVector_natural_left, mixedCoeff_map])

scoped instance instMul : Mul (Mixed F G) := ⟨fun a b => multiplication F G a b⟩

/-- The coefficient product has the tensor vector of F and the tensor
covector of G. -/
theorem coeff_mul (X Y : C) (x : F.obj X) (y : F.obj Y)
    (φ : Dual k (G.obj X)) (ψ : Dual k (G.obj Y)) :
    mixedCoeff F G X x φ * mixedCoeff F G Y y ψ =
      mixedCoeff F G (X ⊗ Y) (tensorVector F X Y x y) (tensorForm G X Y φ ψ) := by
  change multiplication F G _ _ = _
  simp only [multiplication, lift_coeff]
  exact mulBy_coeff F G X Y x y φ ψ

end CatLib.MatrixCoefficient.Mixed
