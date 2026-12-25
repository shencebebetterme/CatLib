/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:35:41 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Words
public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.BaseChange


/-! # Evaluation of scalar extension at arbitrary module objects

The component descends the original endomorphism of the unbalanced
product followed by scalar multiplication. No module input has to be
projective, free, or flat.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Density
open CategoryTheory Category Limits MonoidalCategory CatLib.ModuleObjects.Balanced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  {D : Type*} [Category* D] [Preadditive D] [Linear k D]
  [HasFiniteBiproducts D] [HasCokernels D]
open CatLib.TensorNerve
open scoped TensorProduct

variable (k K) (F : C ⥤ D) [F.Additive] [F.Linear k] [PreservesFiniteColimits F]
  {n : ℕ} (r : K) (s : Cochains F (Fin (n+1)))

/-- Naturality along any map out of a freely extended diagram. -/
theorem evaluate {X : Strings C n} {Y : Strings (ModuleObjects k K C) n}
    (u : Diagram.image (extension k K C) X ⟶ Y) :
    F.map (gen k K _ ≫ hom (u.app (bot_le : ⊥ ≤ ⊤))) ≫
        hom ((cochainEquiv k K F n (r ⊗ₜ[k] s)).asHom.app Y) =
      s.asHom.app X ≫ F.map (gen k K _ ≫ hom (u.app (bot_le : ⊥ ≤ ⊤))) ≫
        F.map ((Y.edge (bot_le : ⊥ ≤ ⊤)).ρ r).asHom := by
  let t := cochainEquiv k K F n (r ⊗ₜ[k] s)
  let v := u.app (bot_le : ⊥ ≤ ⊤)
  have e : F.map (hom v) ≫ hom (t.asHom.app Y) =
      hom (t.asHom.app (Diagram.image (extension k K C) X)) ≫ F.map (hom v) :=
    congrArg hom (t.asHom.naturality u)
  conv_lhs => rw [F.map_comp]
  erw [assoc, e, ← assoc, cochainEquiv_gen, assoc, ← F.map_comp]
  exact congrArg (s.asHom.app X ≫ ·) <| Eq.trans
    (congrArg F.map ((gen_ρ (X := X.edge (bot_le : ⊥ ≤ ⊤)) v r).symm.trans
      (assoc _ _ _).symm)) (F.map_comp _ _)

/-- Component formula on arbitrary tuples in total-product coordinates. -/
theorem evaluate_word (X : Fin n → ModuleObjects k K C) :
    F.map (quotient X) ≫
      hom ((cochainEquiv k K F n (r ⊗ₜ[k] s)).asHom.app ((tuples _ n).functor.obj X)) =
    s.asHom.app ((tuples _ n).functor.obj (ground X)) ≫
      F.map (quotient X) ≫ F.map ((word X).ρ r).asHom :=
  evaluate k K F r s (presentWord X)

end CatLib.ModuleObjects.Density
