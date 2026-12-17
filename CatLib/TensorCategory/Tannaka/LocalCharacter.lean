/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:01:12 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.WordSpan
public import CatLib.TensorCategory.Tannaka.OnWords
public import CatLib.TensorCategory.Tannaka.MixedCharacters

/-! # Realizing a local character as a transformation on tensor words

Extend the character to a linear functional on the mixed coend.
The extension need not be multiplicative outside the chosen stage.
On tensor words its matrix coefficients satisfy the required relations.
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
variable [Linear k C] [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
  [∀ X, FiniteDimensional k (G.obj X)]

/-- A natural transformation realizing a character on every word. -/
theorem realize {s : Finset C} (χ : stage F G s →ₐ[k] k) :
    ∃ a : F ⟶ G, OnWords s a ∧ ∀ X (hx : Word s X) x φ,
      φ ((a.app X).hom x) = χ (point F G hx x φ) := by
  obtain ⟨l,hl⟩ := LinearMap.exists_extend (p := (stage F G s).toSubmodule)
    χ.toLinearMap
  let a := mixedTransformation F G l
  have ev (X : C) (hx : Word s X) (x : F.obj X) (φ : Dual k (G.obj X)) :
      φ ((a.app X).hom x) = χ (point F G hx x φ) :=
    (mixedComponent_apply F G l X φ x).trans (DFunLike.congr_fun hl (point F G hx x φ))
  refine ⟨a,⟨?_,?_⟩,ev⟩
  · apply (cancel_mono (η G)).mp
    rw [Functor.Monoidal.ε_η]
    apply ModuleCat.hom_ext
    apply (LinearMap.ringLmapEquivSelf k k k).injective
    change (η G).hom ((a.app _).hom ((ε F).hom (1 : k))) = 1
    exact (ev _ (.unit s) ((ε F).hom (1 : k)) (η G).hom).trans (map_one χ)
  · intro X Y hx hy
    apply (cancel_mono (δ G X Y)).mp
    rw [Category.assoc (a.app X ⊗ₘ _), Functor.Monoidal.μ_δ, Category.comp_id]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change (δ G X Y).hom ((a.app _).hom ((μ F X Y).hom (x ⊗ₜ[k] y))) =
      (a.app X).hom x ⊗ₜ[k] (a.app Y).hom y
    apply FiniteDual.tensor_ext id id (fun _ _ h => (evalEquiv k (G.obj X)).injective
      (LinearMap.ext h)) (fun _ _ h => (evalEquiv k (G.obj Y)).injective (LinearMap.ext h))
    intro φ ψ
    change copair (F := G) φ ψ
      ((a.app _).hom ((μ F X Y).hom (x ⊗ₜ[k] y))) =
      φ ((a.app X).hom x) * ψ ((a.app Y).hom y)
    rw [ev _ (hx.tensor hy), ev X hx, ev Y hy, ← map_mul, point_mul, tensorForm_eq]
    rfl

end CatLib.MatrixCoefficient.Mixed
