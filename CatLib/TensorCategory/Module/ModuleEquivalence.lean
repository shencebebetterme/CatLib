/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 05:43:47 +08:00
-/
module

public import CatLib.TensorCategory.Module.AdjointLineator
public import CatLib.TensorCategory.Module.RegularModuleFunctors

/-! # Inverse module equivalences

For a strong module functor inducing an equivalence, its inverse has the
mate lineator. Both triangular comparisons respect the actions.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction
variable {C M N : Type*} [Category* C] [Category* M] [Category* N] [MonoidalCategory C]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  (k : Type*) [CommSemiring k] [Preadditive C] [Preadditive M] [Preadditive N]
  [Linear k C] [Linear k M] [Linear k N]
  [∀ m : M, (actionRight C m).Linear k] [∀ n : N, (actionRight C n).Linear k]

private theorem scalar_action (m : M) (r : k) (I : C) :
    (r • 𝟙 I) ⊵ₗ m = r • 𝟙 (I ⊙ₗ m) :=
  ((actionRight C m).map_smul r (𝟙 I)).trans (congrArg (r • ·) ((actionRight C m).map_id I))

/-- The scalar `r · id_m` acts through the tensor unit. A strong module functor
between actions linear in the acting variable therefore preserves scalars. -/
@[instance 100] theorem linearOfAction (F : ModuleFunctor C M N) : F.toFunctor.Linear k := by
  rw [Functor.linear_iff]
  intro m r
  let I := 𝟙_ C
  have w := μₗ_naturality_left F.toFunctor (r • 𝟙 I) m
  rw [scalar_action k m r I, scalar_action k (F.toFunctor.obj m) r I] at w
  have wi : F.toFunctor.map (r • 𝟙 (I ⊙ₗ m)) = r • 𝟙 _ := by
    apply (cancel_epi (μₗ F.toFunctor I m)).mp
    rw [← w, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  apply (cancel_epi (F.toFunctor.map (λₗ[C] m).hom)).mp
  rw [← F.toFunctor.map_comp, Linear.comp_smul, Category.comp_id,
    ← Category.id_comp (λₗ[C] m).hom, ← Linear.smul_comp, F.toFunctor.map_comp, wi]
  rw [Linear.smul_comp, Category.id_comp]
  simp

end CatLib.ModuleFunctor

namespace CatLib.ModuleEquivalence
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear Functor.OplaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N] (F : ModuleEquivalence C M N)

local notation "e" => F.toFunctor.asEquivalence

/-- For an equivalence the mate is invertible, since its expression
`η ≫ G(δ_F) ≫ G(X · ε)` is a composite of isomorphisms. -/
def inverse : ModuleEquivalence C N M := by
  letI := ModuleAdjunction.rightAdjointLax (F := F.toFunctor) (C := C) (e).toAdjunction
  letI (X : C) (n : N) : IsIso (μₗ (e).inverse X n) := by
    change IsIso (ModuleAdjunction.lineator (F := F.toFunctor) (C := C) (e).toAdjunction X n)
    unfold ModuleAdjunction.lineator
    rw [Adjunction.homEquiv_unit]
    change IsIso ((e).unitIso.hom.app _ ≫ (e).inverse.map
      (δₗ F.toFunctor X _ ≫ X ⊴ₗ (e).counitIso.hom.app n))
    infer_instance
  exact { toFunctor := (e).inverse, linear := ModuleInternalHom.leftLinearOfIsIso (C := C) _ }

/-- The unit `Id_M ≅ G F` commutes with each module lineator. -/
def unitIso : ModuleFunctor.id C M ≅ F.toModuleFunctor.comp F.inverse.toModuleFunctor := by
  let t := ModuleAdjunction.moduleUnit (P := F.toModuleFunctor) (Q := F.inverse.toModuleFunctor)
    (e).toAdjunction (ModuleAdjunction.lineator_counit (F := F.toFunctor) (C := C) (e).toAdjunction)
  exact ModuleFunctor.isoMk (e).unitIso t.comm
    (IsModuleNatTrans.inv (F := (ModuleFunctor.id C M).toFunctor)
      (G := (F.toModuleFunctor.comp F.inverse.toModuleFunctor).toFunctor) (e).unitIso t.comm)

/-- The counit `F G ≅ Id_N` commutes with each module lineator. -/
def counitIso : F.inverse.toModuleFunctor.comp F.toModuleFunctor ≅ ModuleFunctor.id C N := by
  let t := ModuleAdjunction.moduleCounit (P := F.toModuleFunctor) (Q := F.inverse.toModuleFunctor)
    (e).toAdjunction (ModuleAdjunction.lineator_counit (F := F.toFunctor) (C := C) (e).toAdjunction)
  exact ModuleFunctor.isoMk (e).counitIso t.comm
    (IsModuleNatTrans.inv (F := (F.inverse.toModuleFunctor.comp F.toModuleFunctor).toFunctor)
      (G := (ModuleFunctor.id C N).toFunctor) (e).counitIso t.comm)

end CatLib.ModuleEquivalence
