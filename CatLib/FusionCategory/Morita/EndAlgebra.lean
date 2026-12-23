/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:46:10 +08:00
-/
module

public import CatLib.FusionCategory.Morita.NonzeroProduct
public import CatLib.FusionCategory.IndecomposablePresentation
public import CatLib.FusionCategory.SemisimpleDual
public import CatLib.TensorCategory.Module.SimpleAlgebraDual

/-! # Internal ends of arbitrary nonzero objects in indecomposable modules -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleInternalHom
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits Bimodule
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe v
variable {C M : Type*} [Category.{v} C] [MonoidalCategory C] [Category.{v} M]
  [Abelian M] [MonoidalLeftAction C M]
  (ss : ∀ n : M, IsFiniteSemisimple n) (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
  {m : M} (nz : ¬ IsZero m) {H : M → C} (h : ∀ n, ModuleInternalHom C m n (H n))
include ss irr nz

theorem faithful_of_nonzero : (functor h).Faithful where
  map_injective {a b} f g eq := by
    apply Semisimple.map_ext_simple (𝟭 M) (ss a)
    intro j t
    obtain ⟨X, q, epi⟩ := irr.exists_translate_epi_of_not_isZero ss nz j
    apply (cancel_epi q).mp
    change q ≫ t ≫ f = q ≫ t ≫ g
    rw [← Category.assoc, ← Category.assoc]
    apply ((actionAdjunction h).homEquiv X b).injective
    exact ((actionAdjunction h).homEquiv_naturality_right (q ≫ t) f).trans
      ((congrArg ((actionAdjunction h).homEquiv X a (q ≫ t) ≫ ·) eq).trans
        ((actionAdjunction h).homEquiv_naturality_right (q ≫ t) g).symm)

variable [Abelian C] [RightRigidCategory C]

/-- The comparison n ↦ [m,n] intertwines the C-action and gives M ≃ Mod_C([m,m]). -/
def reconstructionFromNonzero : ModuleEquivalence C M (RightModules (endAlgebra (h m)).X) := by
  let := faithful_of_nonzero ss irr nz h
  let (n : M) : Projective n := projective_of_semisimple ss n
  let := (exact_of_all_projective (functor h)).2
  exact { toModuleFunctor := comparisonModuleFunctor h
          isEquivalence := (reconstructionOfFaithful h).isEquivalence_functor }


end CatLib.ModuleInternalHom

namespace CatLib.Bimodule
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type*} [Category* C] [FusionCategory k C] (B : Mon C)

include k in
theorem simple_of_modules [Nonempty (SimpleClass (RightModules B.X))]
    (ss : ∀ n : RightModules B.X, IsFiniteSemisimple n)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := RightModules B.X)) :
    Simple ((toActionModules B B).obj (Bimod.regular B)) := by
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k B.X
  let := Bimodule.linearModuleCategory k B
  let := DualModuleCategory.fusion k ss irr
  let := (DualModuleCategory.fusion k ss irr).rigid
  let e := (unmopEquiv (RightExactModuleFunctor C (RightModules B.X) (RightModules B.X) k)).trans
    (RightExactModuleFunctor.evaluate k B B)
  let D := DualModuleCategory C (RightModules B.X) k
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  let : Simple ((RightExactModuleFunctor.evaluate k B B).functor.obj (𝟙_ D).unmop) :=
    simple_obj e.functor (𝟙_ D)
  exact Simple.of_iso (evaluateUnitIso k B).symm

end CatLib.Bimodule
