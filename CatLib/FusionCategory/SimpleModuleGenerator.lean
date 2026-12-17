/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 11:23:44 +08:00
-/
module

public import CatLib.TensorCategory.Module.Reconstruction
public import CatLib.FusionCategory.ModuleSupport

/-! # Reconstruction from one simple module object

In an indecomposable semisimple module category every simple object is a
quotient of a translate of a fixed simple m. Consequently the functor
[m,−] detects morphisms, and its comparison with right [m,m]-modules is an
equivalence. This form allows the algebra to depend on a chosen simple object.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleInternalHom
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
universe v
variable {C M : Type*} [Category.{v} C] [MonoidalCategory C] [Category.{v} M] [Abelian M] [MonoidalLeftAction C M]
  (ss : ∀ n : M, IsFiniteSemisimple n) (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
  (i : SimpleClass M) {H : M → C} (h : ∀ n, ModuleInternalHom C i.rep n (H n))

include ss irr in
/-- If M is indecomposable, the functor [i,−] out of any simple i is faithful. -/
theorem faithful_of_indecomposable : (functor h).Faithful where
  map_injective {a b} f g eq := by
    apply Semisimple.map_ext_simple (𝟭 M) (ss a)
    intro j t
    obtain ⟨X, q, epi⟩ := irr.exists_translate_epi ss i j
    apply (cancel_epi q).mp
    change q ≫ t ≫ f = q ≫ t ≫ g
    rw [← Category.assoc, ← Category.assoc]
    apply ((actionAdjunction h).homEquiv X b).injective
    exact ((actionAdjunction h).homEquiv_naturality_right (q ≫ t) f).trans
      ((congrArg ((actionAdjunction h).homEquiv X a (q ≫ t) ≫ ·) eq).trans
        ((actionAdjunction h).homEquiv_naturality_right (q ≫ t) g).symm)

variable [Abelian C] [RightRigidCategory C]

/-- The comparison n ↦ [i,n] intertwines the C-action and gives M ≃ Mod_C([i,i]). -/
def reconstructionFromSimple : ModuleEquivalence C M (RightModules (endAlgebra (h i.rep)).X) := by
  let := faithful_of_indecomposable ss irr i h
  let (n : M) : Projective n := projective_of_semisimple ss n
  let := (exact_of_all_projective (functor h)).2
  exact { toModuleFunctor := comparisonModuleFunctor h
          isEquivalence := (reconstructionOfFaithful h).isEquivalence_functor }

/-- Any chosen representing object A for [i,i] can be used as the algebra carrier
in reconstruction. Its product is the composition induced by its evaluation. -/
def reconstructionWithEnd {A : C} (e : ModuleInternalHom C i.rep i.rep A) :
    ModuleEquivalence C M (RightModules (endAlgebra e).X) := by
  classical
  let w (n : M) : Σ X : C, ModuleInternalHom C i.rep n X := ⟨H n, h n⟩
  let w' := Function.update w i.rep ⟨A, e⟩
  let Q (q : Σ X : C, ModuleInternalHom C i.rep i.rep X) := ModuleEquivalence C M (RightModules (endAlgebra q.2).X)
  exact cast (congrArg Q (show w' i.rep = ⟨A,e⟩ from Function.update_self ..))
    (show Q (w' i.rep) from
      reconstructionFromSimple ss irr i (fun n => (w' n).2))

end CatLib.ModuleInternalHom
