/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:23:53 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Comparison
public import CatLib.CategoryTheory.Abelian.ExternalEnd

/-! # Finite free covers for the comparison functor

The fiber of a corepresenting object at its universal vector is the regular
module of the endomorphism algebra. A basis of any representation therefore
gives an epimorphism from the image of a finite sum of copies of that object.
Intertwiners from such a sum to another fiber lift to the source.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd
open CategoryTheory Limits FiniteRightAdjoint
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{w} k)
    [∀ X, FiniteDimensional k (F.obj X)]

/-- The universal vector of a corepresenting object may be sent to any vector
of any representation by an intertwiner. -/
theorem exists_intertwiner_of_bijective_evaluation {P : C} (v : F.obj P)
    (hv : Function.Bijective (endEvaluation F P v)) (M : FiniteModuleRep k (End F)) (y : M.V) :
    ∃ t : (comparison k F).obj P ⟶ M, t.hom.hom v = y := by
  let L := LinearEquiv.ofBijective (endEvaluation F P v) hv
  let ev : End F →ₗ[k] M.V :=
    { toFun := fun a => M.ρ a y
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let t := ModuleCat.ofHom (ev.comp L.symm.toLinearMap)
  have comp (a : End F) : t.hom (L a) = M.ρ a y := by
    change ev (L.symm (L a)) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨⟨t, ?_⟩, ?_⟩
  · intro a x
    obtain ⟨b, rfl⟩ := L.surjective x
    change t.hom (L (a * b)) = M.ρ a (t.hom (L b))
    rw [comp, comp, map_mul]
    rfl
  · change t.hom (L 1) = _
    rw [comp, map_one]
    rfl

variable [Abelian C] [Linear k C]

/-- An intertwiner from the fiber of a corepresenting object to a fiber is the
image of the morphism represented by its value on the universal vector. -/
theorem lift_intertwiner_of_represented {P : C} (E : ∀ X, (P ⟶ X) ≃ₗ[k] F.obj X)
    (hE : ∀ {X Y : C} (g : P ⟶ X) (f : X ⟶ Y), E Y (g ≫ f) = (F.map f).hom (E X g))
    {Y : C} (t : (comparison k F).obj P ⟶ (comparison k F).obj Y) :
    ∃ f : P ⟶ Y, F.map f = t.hom := by
  let v := E P (𝟙 P)
  let f := (E Y).symm (t.hom.hom v)
  have e : (F.map f).hom v = t.hom.hom v := by
    rw [show v = E P (𝟙 P) from rfl, ← hE, Category.id_comp]
    exact (E Y).apply_symm_apply _
  refine ⟨f, ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  obtain ⟨a, rfl⟩ := (endEvaluation_bijective F E hE).surjective x
  exact (((comparison k F).map f).comm a v).trans
    ((congrArg ((comparison k F).obj Y |>.ρ a) e).trans (t.comm a v).symm)

variable [F.Additive]

/-- Assemble intertwiners out of the fibers of a finite family. -/
def comparisonDesc {ι : Type} [Fintype ι] (V : ι → C) {M : FiniteModuleRep k (End F)}
    (t : ∀ i, (comparison k F).obj (V i) ⟶ M) : (comparison k F).obj (⨁ V) ⟶ M where
  hom := descMap F V (fun i => (t i).hom)
  comm a x := by
    let p := descMap F V (fun i => (t i).hom)
    have h : a.asHom.app (⨁ V) ≫ p = p ≫ ModuleCat.ofHom (M.ρ a) := by
      apply mapBiproduct_ext F V
      intro i
      dsimp only [p]
      rw [← Category.assoc, a.asHom.naturality, Category.assoc, ι_descMap,
        ← Category.assoc, ι_descMap]
      exact ModuleCat.hom_ext (LinearMap.ext ((t i).comm a))
    exact congrArg (fun f : F.obj (⨁ V) ⟶ M.V => f.hom x) h

variable [FiniteAbelianCategory k C] [F.Linear k] [PreservesFiniteLimits F]

/-- A finite free cover by an object of the comparison image. All intertwiners
from this cover to fibers are induced by morphisms of the source. -/
theorem exists_comparison_cover (M : FiniteModuleRep k (End F)) :
    ∃ (W : C) (p : (comparison k F).obj W ⟶ M), Function.Surjective p.hom.hom ∧
      ∀ (Y : C) (t : (comparison k F).obj W ⟶ (comparison k F).obj Y),
        ∃ f : W ⟶ Y, F.map f = t.hom := by
  classical
  obtain ⟨P, E, hE⟩ := FiniteLeftAdjoint.vectorFunctor_represented k F
  let v := E P (𝟙 P)
  let b := Module.finBasis k M.V
  let V (_ : Fin (Module.finrank k M.V)) := P
  choose t ht using fun i => exists_intertwiner_of_bijective_evaluation k F v
    (endEvaluation_bijective F E hE) M (b i)
  let p := comparisonDesc k F V t
  refine ⟨⨁ V, p, ?_, ?_⟩
  · have gen (i) : p.hom.hom ((F.map (biproduct.ι V i)).hom v) = b i := by
      change (F.map (biproduct.ι V i) ≫ descMap F V (fun j => (t j).hom)).hom v = _
      rw [ι_descMap]
      exact ht i
    intro y
    refine ⟨∑ i, b.repr y i • (F.map (biproduct.ι V i)).hom v, ?_⟩
    simp only [map_sum, map_smul, gen]
    exact b.sum_repr y
  · intro Y h
    choose u hu using fun i => lift_intertwiner_of_represented k F E hE
      ((comparison k F).map (biproduct.ι V i) ≫ h)
    refine ⟨biproduct.desc u, mapBiproduct_ext F V fun i => ?_⟩
    rw [← F.map_comp, biproduct.ι_desc]
    exact hu i

end CatLib.FiberEnd
