/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:58:39 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.FreeAdjunction
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Finite


/-! # Balanced quotients inside a linear monoidal category

For finite projective commutative K a single cokernel imposes all relations
(a x) ⊗ y = x ⊗ (a y). No generator of the ambient category is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Balanced
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]

variable (M N : ModuleObjects k K C)

/-- The regular projective presentation of the scalar object. -/
abbrev p (k K : Type*) [CommRing k] [CommRing K] [Algebra k K] [Module.Finite k K]
    [Module.Projective k K] := DualFamily.ofProjective k K

/-- The linear family of balancing relations. -/
def relations : K →ₗ[k] (M.obj ⊗ N.obj ⟶ M.obj ⊗ N.obj) where
  toFun a := (M.ρ a).asHom ▷ N.obj - M.obj ◁ (N.ρ a).asHom
  map_add' a b := by simp; abel
  map_smul' r a := by simp [smul_sub]

def relation : (p k K).obj (M.obj ⊗ N.obj) ⟶ M.obj ⊗ N.obj :=
  (p k K).desc (relations M N)

@[reassoc] theorem ι_relation (a : K) :
    (p k K).ι (M.obj ⊗ N.obj) a ≫ relation M N =
      (M.ρ a).asHom ▷ N.obj - M.obj ◁ (N.ρ a).asHom :=
  (p k K).ι_desc (relations M N) a

abbrev product := cokernel (relation M N)

/-- The projection from the ordinary product. -/
def q : M.obj ⊗ N.obj ⟶ product M N := cokernel.π _

instance : Epi (q M N) := by unfold q; infer_instance

@[reassoc] theorem balance (a : K) :
    (M.ρ a).asHom ▷ N.obj ≫ q M N = M.obj ◁ (N.ρ a).asHom ≫ q M N := by
  apply sub_eq_zero.mp
  rw [← Preadditive.sub_comp, ← ι_relation, assoc, q, cokernel.condition, comp_zero]

variable {M N} {Z : C}

def desc (f : M.obj ⊗ N.obj ⟶ Z)
    (h : ∀ a, (M.ρ a).asHom ▷ N.obj ≫ f = M.obj ◁ (N.ρ a).asHom ≫ f) : product M N ⟶ Z :=
  cokernel.desc (relation M N) f (by
    apply (p k K).hom_ext
    intro a
    rw [ι_relation_assoc, Preadditive.sub_comp, h, sub_self, comp_zero])

@[reassoc] theorem q_desc (f : M.obj ⊗ N.obj ⟶ Z)
    (h : ∀ a, (M.ρ a).asHom ▷ N.obj ≫ f = M.obj ◁ (N.ρ a).asHom ≫ f) :
    q M N ≫ desc f h = f := cokernel.π_desc _ _ _

end CatLib.ModuleObjects.Balanced
