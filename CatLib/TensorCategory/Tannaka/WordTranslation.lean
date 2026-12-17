/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:02:46 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.WordSpan
public import CatLib.TensorCategory.Tannaka.OnWords
public import CatLib.TensorCategory.Tannaka.Homogeneous

/-! # Translations of the mixed coend

Natural endomorphisms of the two functors act on the vector and covector
of each coefficient. On a stage where both endomorphisms are compatible
with tensor products, the action defines an algebra endomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient.Mixed
open CategoryTheory Limits MonoidalCategory Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

open Functor.LaxMonoidal Functor.OplaxMonoidal Tannaka

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
  [RightRigidCategory C] [EssentiallySmall.{u} C] [Abelian C]
  (F G : C ⥤ ModuleCat.{u} k) [F.Monoidal] [G.Monoidal]
  [HasColimit (mixedDual F G)] [PreservesFiniteLimits F]

variable (p : F ⟶ F) (r : G ⟶ G)

/-- The two commuting linear actions on mixed coefficients. -/
def translate : Mixed F G →ₗ[k] Mixed F G :=
  lift F G (fun X x =>
    (mixedCoeff F G X ((p.app X).hom x)).comp (r.app X).hom.dualMap)
    (by
      intro X Y f x φ
      have e : (p.app Y).hom ((F.map f).hom x) = (F.map f).hom ((p.app X).hom x) :=
        DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (p.naturality f)) x
      have d : (G.map f).hom.dualMap ((r.app Y).hom.dualMap φ) =
          (r.app X).hom.dualMap ((G.map f).hom.dualMap φ) :=
        LinearMap.ext fun y => congrArg φ
          (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (r.naturality f)) y)
      simp only [LinearMap.comp_apply, e, mixedCoeff_map, d])

omit [RightRigidCategory C] in
theorem translate_coeff (X : C) (x : F.obj X) (φ : Dual k (G.obj X)) :
    translate F G p r (mixedCoeff F G X x φ) =
      mixedCoeff F G X ((p.app X).hom x) ((r.app X).hom.dualMap φ) := by
  rw [translate, lift_coeff]
  rfl

variable {F G p r} {s : Finset C} (hp : OnWords s p) (hr : OnWords s r)
include hp hr

theorem translate_one : translate F G p r 1 = 1 := by
  have u : (p.app (𝟙_ C)).hom ((ε F).hom (1 : k)) = (ε F).hom (1 : k) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hp.unit) (1 : k)
  have v : (r.app (𝟙_ C)).hom.dualMap (η G).hom = (η G).hom :=
    congrArg ModuleCat.Hom.hom hr.counit
  rw [one_eq, translate_coeff, u, v]

theorem translate_mul_word {X Y} (hx : Word s X) (hy : Word s Y)
    (x : F.obj X) (y : F.obj Y) (φ : Dual k (G.obj X)) (ψ : Dual k (G.obj Y)) :
    translate F G p r (mixedCoeff F G X x φ * mixedCoeff F G Y y ψ) =
      translate F G p r (mixedCoeff F G X x φ) *
      translate F G p r (mixedCoeff F G Y y ψ) := by
  have v : (p.app (X ⊗ Y)).hom (tensorVector F X Y x y) =
      tensorVector F X Y ((p.app X).hom x) ((p.app Y).hom y) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (hp.tensor hx hy)) (x ⊗ₜ[k] y)
  have d : (r.app (X ⊗ Y)).hom.dualMap (tensorForm G X Y φ ψ) =
      tensorForm G X Y ((r.app X).hom.dualMap φ) ((r.app Y).hom.dualMap ψ) := by
    rw [tensorForm_eq, tensorForm_eq]
    apply LinearMap.ext
    intro z
    change FiniteDual.pair φ ψ (((r.app (X ⊗ Y)) ≫ δ G X Y).hom z) =
      FiniteDual.pair (φ.comp (r.app X).hom) (ψ.comp (r.app Y).hom) ((δ G X Y).hom z)
    rw [hr.cotensor hx hy, pair_comp]
    rfl
  rw [coeff_mul, translate_coeff, v, d, translate_coeff, translate_coeff, coeff_mul]

theorem translate_mul {a b} (ha : WordSum F G s a) (hb : WordSum F G s b) :
    translate F G p r (a * b) = translate F G p r a * translate F G p r b := by
  induction ha with
  | add _ _ h j => rw [add_mul, map_add, map_add, add_mul, h, j]
  | single hx x φ =>
    induction hb with
    | add _ _ h j => rw [mul_add, map_add, map_add, mul_add, h, j]
    | single hy y ψ => exact translate_mul_word hp hr hx hy x y φ ψ

variable [Linear k C] [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
  [∀ X, FiniteDimensional k (G.obj X)]

omit hp hr in
theorem translate_mem (p : F ⟶ F) (r : G ⟶ G) {a} (ha : a ∈ stage F G s) :
    translate F G p r a ∈ stage F G s := by
  have sum := wordSum_of_mem F G ha
  clear ha
  induction sum with
  | single h x φ => rw [translate_coeff]; exact contains_word F G s h _ _
  | add _ _ h j => rw [map_add]; exact (stage F G s).add_mem h j

/-- Restrict the two-sided translation to a finite stage. -/
def stageMap : stage F G s →ₐ[k] stage F G s where
  toFun a := ⟨translate F G p r a.val, translate_mem p r a.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (translate_one hp hr)
  map_add' a b := Subtype.ext (map_add _ a.val b.val)
  map_mul' a b := Subtype.ext (translate_mul hp hr
    (wordSum_of_mem F G a.property) (wordSum_of_mem F G b.property))
  commutes' a := by
    apply Subtype.ext
    change translate F G p r (algebraMap k (Mixed F G) a) = algebraMap k (Mixed F G) a
    rw [Algebra.algebraMap_eq_smul_one, map_smul, translate_one hp hr]

end CatLib.MatrixCoefficient.Mixed
