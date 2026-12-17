/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:45:46 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.ExternalProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Endomorphisms of external products (EGNO 1.8.15)

The canonical algebra map tensors the components of natural endomorphisms.
For corepresentable vector-valued functors, evaluation at the two universal
vectors identifies this map with the tensor product of two linear equivalences.
-/

@[expose] public section
noncomputable section

namespace CatLib

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalCategory.ExternalProduct TensorProduct

universe w u₁ u₂ v₁ v₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

section AlgebraMap

variable (k : Type w) [CommSemiring k]
  {V : Type*} [Category* V] [Preadditive V] [Linear k V]
  [MonoidalCategory V] [MonoidalPreadditive V] [MonoidalLinear k V]
  (F : C ⥤ V) (G : D ⥤ V)

/-- Tensor two natural endomorphisms, independently in the two variables. -/
def externalEndBilinear : End F →ₗ[k] End G →ₗ[k] End (F ⊠ G) where
  toFun a := {
    toFun := fun b => ⟨(externalProductBifunctor C D V).map (Prod.mkHom a.asHom b.asHom)⟩
    map_add' := by
      intro b b'
      refine End.ext (NatTrans.ext (funext fun X => ?_))
      simp [externalProduct, Preadditive.comp_add]
    map_smul' := by
      intro r b
      refine End.ext (NatTrans.ext (funext fun X => ?_))
      simp [externalProduct] }
  map_add' := by
    intro a a'
    refine LinearMap.ext fun b => End.ext (NatTrans.ext (funext fun X => ?_))
    simp [externalProduct, Preadditive.add_comp]
  map_smul' := by
    intro r a
    refine LinearMap.ext fun b => End.ext (NatTrans.ext (funext fun X => ?_))
    simp [externalProduct]

/-- The canonical algebra map on endomorphisms of the external product of diagrams.
It is defined for any linear monoidal target. -/
def externalEndAlgHom : End F ⊗[k] End G →ₐ[k] End (F ⊠ G) :=
  Algebra.TensorProduct.algHomOfLinearMapTensorProduct
    (TensorProduct.lift (externalEndBilinear k F G))
    (fun a a' b b' => End.ext ((externalProductBifunctor C D V).map_comp
      (Prod.mkHom a'.asHom b'.asHom) (Prod.mkHom a.asHom b.asHom)))
    (End.ext ((externalProductBifunctor C D V).map_id (F, G)))

@[simp]
theorem externalEndAlgHom_tmul_app (a : End F) (b : End G) (X : C) (Y : D) :
    (externalEndAlgHom k F G (a ⊗ₜ[k] b)).asHom.app (X, Y) =
      a.asHom.app X ⊗ₘ b.asHom.app Y := by
  change ((externalProductBifunctor C D V).map (Prod.mkHom a.asHom b.asHom)).app (X, Y) = _
  rw [externalProductBifunctor_map_app, tensorHom_def]

end AlgebraMap

section Evaluation

variable {k : Type w} [CommRing k] (F : C ⥤ ModuleCat.{w} k)

/-- Evaluate a natural endomorphism at a specified vector in a specified fiber. -/
def endEvaluation (P : C) (x : F.obj P) : End F →ₗ[k] F.obj P where
  toFun a := (a.asHom.app P).hom x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The linear Yoneda argument for endomorphisms. If `F` is corepresented by
`P`, the value on the universal vector determines the natural endomorphism,
and any vector in `F(P)` can be that value. -/
theorem endEvaluation_bijective [Preadditive C] [Linear k C] {P : C}
    (E : ∀ X, (P ⟶ X) ≃ₗ[k] F.obj X)
    (hE : ∀ {X Y : C} (g : P ⟶ X) (f : X ⟶ Y), E Y (g ≫ f) = (F.map f).hom (E X g)) :
    Function.Bijective (endEvaluation F P (E P (𝟙 P))) := by
  constructor
  · intro a b hab
    refine End.ext (NatTrans.ext (funext fun X => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)))
    obtain ⟨g, rfl⟩ := (E X).surjective x
    have nat (t : End F) :
        (t.asHom.app X).hom (E X g) = (F.map g).hom (endEvaluation F P (E P (𝟙 P)) t) := by
      have h := congrArg (fun f => ModuleCat.Hom.hom f (E P (𝟙 P))) (t.asHom.naturality g)
      change (t.asHom.app X).hom ((F.map g).hom (E P (𝟙 P))) = _ at h
      rwa [← hE, Category.id_comp] at h
    rw [nat a, nat b, hab]
  · intro x
    let t (X : C) := (E X).toLinearMap.comp
      ((Linear.leftComp k X ((E P).symm x)).comp (E X).symm.toLinearMap)
    refine ⟨⟨{ app := fun X => ModuleCat.ofHom (t X)
               naturality := ?_ }⟩, ?_⟩
    · intro X Y f
      refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
      obtain ⟨g, rfl⟩ := (E X).surjective y
      change t Y ((F.map f).hom (E X g)) = (F.map f).hom (t X (E X g))
      simp only [← hE, t, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, Linear.leftComp_apply, Category.assoc]
    · change t P (E P (𝟙 P)) = x
      simp [t]

end Evaluation

section ExternalEvaluation

variable {k : Type w} [CommRing k] (F : C ⥤ ModuleCat.{w} k) (G : D ⥤ ModuleCat.{w} k)

/-- If the vectors `x` and `y` generate their respective functors under
transport, the single pure tensor `x ⊗ y` detects all natural endomorphisms
of the external product. -/
theorem externalEndEvaluation_injective {P : C} {Q : D} (x : F.obj P) (y : G.obj Q)
    (hx : ∀ X, Function.Surjective fun f : P ⟶ X => (F.map f).hom x)
    (hy : ∀ Y, Function.Surjective fun g : Q ⟶ Y => (G.map g).hom y) :
    Function.Injective (endEvaluation (F ⊠ G) (P, Q) (x ⊗ₜ[k] y)) := by
  intro a b hab
  refine End.ext (NatTrans.ext (funext fun (X, Y) =>
    ModuleCat.MonoidalCategory.tensor_ext fun u v => ?_))
  obtain ⟨f, rfl⟩ := hx X u
  obtain ⟨g, rfl⟩ := hy Y v
  have nat (t : End (F ⊠ G)) :
      (t.asHom.app (X, Y)).hom ((F.map f).hom x ⊗ₜ[k] (G.map g).hom y) =
      ((F ⊠ G).map (Prod.mkHom f g)).hom (endEvaluation (F ⊠ G) (P, Q) (x ⊗ₜ[k] y) t) := by
    have h := congrArg (fun w => ModuleCat.Hom.hom w (x ⊗ₜ[k] y))
      (t.asHom.naturality (Prod.mkHom f g))
    exact h
  rw [nat a, nat b, hab]

/-- After evaluation on a pure tensor, the canonical algebra map is the tensor
product of the two individual evaluation maps. -/
theorem externalEndEvaluation_comp {P : C} {Q : D} (x : F.obj P) (y : G.obj Q) :
    (endEvaluation (F ⊠ G) (P, Q) (x ⊗ₜ[k] y)).comp (externalEndAlgHom k F G).toLinearMap =
      TensorProduct.map (endEvaluation F P x) (endEvaluation G Q y) := by
  refine TensorProduct.ext' fun a b => ?_
  change ((externalEndAlgHom k F G (a ⊗ₜ[k] b)).asHom.app (P, Q)).hom (x ⊗ₜ[k] y) = _
  rw [externalEndAlgHom_tmul_app]
  rfl

/-- Corepresentability of the two functors suffices for the external product
map to be bijective. The two source categories may differ. -/
theorem externalEndAlgHom_bijective_of_represented
    [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] {P : C} {Q : D}
    (E : ∀ X, (P ⟶ X) ≃ₗ[k] F.obj X)
    (hE : ∀ {X Y : C} (g : P ⟶ X) (f : X ⟶ Y), E Y (g ≫ f) = (F.map f).hom (E X g))
    (L : ∀ X, (Q ⟶ X) ≃ₗ[k] G.obj X)
    (hL : ∀ {X Y : D} (g : Q ⟶ X) (f : X ⟶ Y), L Y (g ≫ f) = (G.map f).hom (L X g)) :
    Function.Bijective (externalEndAlgHom k F G) := by
  let x := E P (𝟙 P)
  let y := L Q (𝟙 Q)
  let ev := endEvaluation (F ⊠ G) (P, Q) (x ⊗ₜ[k] y)
  have inj : Function.Injective ev := by
    apply externalEndEvaluation_injective
    · intro X
      simpa only [x, ← hE, Category.id_comp] using (E X).surjective
    · intro Y
      simpa only [y, ← hL, Category.id_comp] using (L Y).surjective
  have bij : Function.Bijective (ev.comp (externalEndAlgHom k F G).toLinearMap) := by
    dsimp only [ev]
    rw [externalEndEvaluation_comp]
    exact TensorProduct.map_bijective (endEvaluation_bijective F E hE)
      (endEvaluation_bijective G L hL)
  refine ⟨fun _ _ h => bij.injective (congrArg ev h), fun t => ?_⟩
  obtain ⟨z, hz⟩ := bij.surjective (ev t)
  exact ⟨z, inj hz⟩

end ExternalEvaluation

section Finite

variable (k : Type w) [Field k]
  [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
  [Abelian D] [Linear k D] [FiniteAbelianCategory k D]
  (F : C ⥤ ModuleCat.{w} k) (G : D ⥤ ModuleCat.{w} k)
  [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]
  [G.Additive] [G.Linear k] [PreservesFiniteLimits G] [∀ Y, FiniteDimensional k (G.obj Y)]

/-- EGNO Proposition 1.8.15. Tensoring natural endomorphisms gives a canonical
algebra isomorphism for finite-dimensional vector-valued functors on finite
abelian categories. Left exactness suffices, with no faithfulness assumption. -/
def externalEndAlgEquiv : End F ⊗[k] End G ≃ₐ[k] End (F ⊠ G) :=
  AlgEquiv.ofBijective (externalEndAlgHom k F G) (by
    obtain ⟨P, E, hE⟩ := FiniteLeftAdjoint.vectorFunctor_represented k F
    obtain ⟨Q, L, hL⟩ := FiniteLeftAdjoint.vectorFunctor_represented k G
    exact externalEndAlgHom_bijective_of_represented F G E hE L hL)

/-- The component formula in EGNO 1.8.15. -/
@[simp]
theorem externalEndAlgEquiv_tmul_app (a : End F) (b : End G) (X : C) (Y : D) :
    (externalEndAlgEquiv k F G (a ⊗ₜ[k] b)).asHom.app (X, Y) =
      a.asHom.app X ⊗ₘ b.asHom.app Y :=
  externalEndAlgHom_tmul_app k F G a b X Y

/-- Evaluation of the component formula on pure tensors of vectors. -/
theorem externalEndAlgEquiv_tmul_apply (a : End F) (b : End G) {X : C} {Y : D}
    (x : F.obj X) (y : G.obj Y) :
    ((externalEndAlgEquiv k F G (a ⊗ₜ[k] b)).asHom.app (X, Y)).hom (x ⊗ₜ[k] y) =
      (a.asHom.app X).hom x ⊗ₜ[k] (b.asHom.app Y).hom y := by
  rw [externalEndAlgEquiv_tmul_app]
  rfl

end Finite

end CatLib
