/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
A module functor between C*-module categories is isomorphic to a unitary one.
-/
public import CatLib.TensorCategory.Module.Basic
public import CatLib.TensorCategory.ModuleCategory.AutomaticLinearity
public import CatLib.FusionCategory.Unitarity.ActionMetric
public import CatLib.FusionCategory.Unitarity.Lifting.SemisimpleCStarBridge
public import CatLib.FusionCategory.Unitarity.Lifting.ActionCocycle
public import CatLib.FusionCategory.Unitarity.Lifting.Daggerise
public import CatLib.TensorCategory.UnitaryModule
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

@[expose] public section
open CatLib
/-!
# Unitarising a module functor between C*-module categories

Let `C` be a unitary fusion category and `F : M ⥤ N` a module
functor between unitary `C`-module categories whose daggers are C*-positive. Then `F` is
isomorphic, as a module functor, to one that commutes with the daggers and has unitary lineators.
First conjugate the underlying functor to a dagger functor. Average the lineator squares
on the action in the target using the positive frame of the acting fusion category. Sliding
gives a covariant metric and its square root conjugates the lineators to unitary ones.

## Main definitions

* `CatLib.TensorCategory.conjFunctorLeftLinear`: the module structure of a conjugated functor.
* `CatLib.TensorCategory.actionGram`: the preimage of the other square for a full functor.

## Main results

* `CatLib.TensorCategory.exists_unitary_leftLinear_conjFunctor`: a module dagger functor is conjugate to a
  unitary one.
* `CatLib.TensorCategory.exists_iso_unitary_leftLinear`: the statement for module functors.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped ComplexOrder

namespace CatLib.TensorCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

section Conj

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]

/-- The module structure of `F` carried over to the functor conjugated by `w`. -/
instance conjFunctorLeftLinear (F : M ⥤ N) [F.LeftLinear C] (w : ∀ m, F.obj m ≅ F.obj m) :
    (conjFunctor F w).LeftLinear C where
  μₗ c m := c ⊴ₗ (w m).inv ≫ μₗ F c m ≫ (w (c ⊙ₗ m)).hom
  δₗ c m := (w (c ⊙ₗ m)).inv ≫ δₗ F c m ≫ c ⊴ₗ (w m).hom
  μₗ_naturality_left {c c'} f m := by
    change f ⊵ₗ F.obj m ≫ c' ⊴ₗ (w m).inv ≫ μₗ F c' m ≫ (w (c' ⊙ₗ m)).hom =
      (c ⊴ₗ (w m).inv ≫ μₗ F c m ≫ (w (c ⊙ₗ m)).hom) ≫
        (w (c ⊙ₗ m)).inv ≫ F.map (f ⊵ₗ m) ≫ (w (c' ⊙ₗ m)).hom
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (f ⊵ₗ F.obj m), ← action_exchange, Category.assoc,
      μₗ_naturality_left_assoc]
  μₗ_naturality_right c m m' g := by
    change c ⊴ₗ ((w m).inv ≫ F.map g ≫ (w m').hom) ≫ c ⊴ₗ (w m').inv ≫ μₗ F c m' ≫
        (w (c ⊙ₗ m')).hom =
      (c ⊴ₗ (w m).inv ≫ μₗ F c m ≫ (w (c ⊙ₗ m)).hom) ≫
        (w (c ⊙ₗ m)).inv ≫ F.map (c ⊴ₗ g) ≫ (w (c ⊙ₗ m')).hom
    simp only [actionHomRight_comp, Category.assoc, Iso.hom_inv_id_assoc,
      actionHomRight_hom_inv_assoc, μₗ_naturality_right_assoc]
  μₗ_associativity c d m := by
    change ((c ⊗ d) ⊴ₗ (w m).inv ≫ μₗ F (c ⊗ d) m ≫ (w ((c ⊗ d) ⊙ₗ m)).hom) ≫
        (w ((c ⊗ d) ⊙ₗ m)).inv ≫ F.map (αₗ c d m).hom ≫ (w (c ⊙ₗ d ⊙ₗ m)).hom =
      (αₗ c d (F.obj m)).hom ≫ c ⊴ₗ (d ⊴ₗ (w m).inv ≫ μₗ F d m ≫ (w (d ⊙ₗ m)).hom) ≫
        c ⊴ₗ (w (d ⊙ₗ m)).inv ≫ μₗ F c (d ⊙ₗ m) ≫ (w (c ⊙ₗ d ⊙ₗ m)).hom
    simp only [Category.assoc, Iso.hom_inv_id_assoc, μₗ_associativity_assoc, actionHomRight_comp,
      actionHomRight_hom_inv_assoc, tensor_actionHomRight, Iso.inv_hom_id_assoc]
  μₗ_unitality m := by
    change (λₗ (F.obj m)).hom = ((𝟙_ C) ⊴ₗ (w m).inv ≫ μₗ F (𝟙_ C) m ≫
      (w (𝟙_ C ⊙ₗ m)).hom) ≫ (w (𝟙_ C ⊙ₗ m)).inv ≫ F.map (λₗ m).hom ≫ (w m).hom
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (μₗ F (𝟙_ C) m), ← μₗ_unitality, unit_actionHomRight]
    simp
  δₗ_naturality_left {c c'} f m := by
    change ((w (c ⊙ₗ m)).inv ≫ F.map (f ⊵ₗ m) ≫ (w (c' ⊙ₗ m)).hom) ≫
        (w (c' ⊙ₗ m)).inv ≫ δₗ F c' m ≫ c' ⊴ₗ (w m).hom =
      ((w (c ⊙ₗ m)).inv ≫ δₗ F c m ≫ c ⊴ₗ (w m).hom) ≫ f ⊵ₗ F.obj m
    simp only [Category.assoc, Iso.hom_inv_id_assoc, δₗ_naturality_left_assoc, action_exchange]
  δₗ_naturality_right c m m' g := by
    change ((w (c ⊙ₗ m)).inv ≫ F.map (c ⊴ₗ g) ≫ (w (c ⊙ₗ m')).hom) ≫
        (w (c ⊙ₗ m')).inv ≫ δₗ F c m' ≫ c ⊴ₗ (w m').hom =
      ((w (c ⊙ₗ m)).inv ≫ δₗ F c m ≫ c ⊴ₗ (w m).hom) ≫
        c ⊴ₗ ((w m).inv ≫ F.map g ≫ (w m').hom)
    simp only [actionHomRight_comp, Category.assoc, Iso.hom_inv_id_assoc,
      actionHomRight_hom_inv_assoc, δₗ_naturality_right_assoc]
  δₗ_associativity c d m := by
    change ((w ((c ⊗ d) ⊙ₗ m)).inv ≫ δₗ F (c ⊗ d) m ≫ (c ⊗ d) ⊴ₗ (w m).hom) ≫
        (αₗ c d (F.obj m)).hom =
      ((w ((c ⊗ d) ⊙ₗ m)).inv ≫ F.map (αₗ c d m).hom ≫ (w (c ⊙ₗ d ⊙ₗ m)).hom) ≫
        ((w (c ⊙ₗ d ⊙ₗ m)).inv ≫ δₗ F c (d ⊙ₗ m) ≫ c ⊴ₗ (w (d ⊙ₗ m)).hom) ≫
          c ⊴ₗ ((w (d ⊙ₗ m)).inv ≫ δₗ F d m ≫ d ⊴ₗ (w m).hom)
    simp only [Category.assoc, Iso.hom_inv_id_assoc, actionHomRight_comp,
      actionHomRight_hom_inv_assoc, tensor_actionHomRight, Iso.inv_hom_id, Category.comp_id,
      δₗ_associativity_assoc]
  δₗ_unitality_inv m := by
    change (λₗ (F.obj m)).inv = ((w m).inv ≫ F.map (λₗ m).inv ≫ (w (𝟙_ C ⊙ₗ m)).hom) ≫
      (w (𝟙_ C ⊙ₗ m)).inv ≫ δₗ F (𝟙_ C) m ≫ (𝟙_ C) ⊴ₗ (w m).hom
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (F.map _), ← δₗ_unitality_inv, unit_actionHomRight]
    simp
  μₗ_comp_δₗ c m := by
    change (c ⊴ₗ (w m).inv ≫ μₗ F c m ≫ (w (c ⊙ₗ m)).hom) ≫
      (w (c ⊙ₗ m)).inv ≫ δₗ F c m ≫ c ⊴ₗ (w m).hom = 𝟙 (c ⊙ₗ F.obj m)
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Functor.LeftLinear.μₗ_comp_δₗ_assoc,
      actionHomRight_inv_hom]
  δₗ_comp_μₗ c m := by
    change ((w (c ⊙ₗ m)).inv ≫ δₗ F c m ≫ c ⊴ₗ (w m).hom) ≫
      c ⊴ₗ (w m).inv ≫ μₗ F c m ≫ (w (c ⊙ₗ m)).hom = 𝟙 (F.obj (c ⊙ₗ m))
    simp only [Category.assoc, actionHomRight_hom_inv_assoc,
      Functor.LeftLinear.δₗ_comp_μₗ_assoc, Iso.inv_hom_id]

/-- The family `w` intertwines the lineators of `F` and of the conjugated functor. -/
theorem μₗ_comp_conjFunctorIso (F : M ⥤ N) [F.LeftLinear C] (w : ∀ m, F.obj m ≅ F.obj m)
    (c : C) (m : M) :
    μₗ F c m ≫ (conjFunctorIso F w).hom.app (c ⊙ₗ m) =
      c ⊴ₗ (conjFunctorIso F w).hom.app m ≫ μₗ (conjFunctor F w) c m := by
  change μₗ F c m ≫ (w (c ⊙ₗ m)).hom = c ⊴ₗ (w m).hom ≫ c ⊴ₗ (w m).inv ≫ _
  exact (actionHomRight_hom_inv_assoc c (w m) _).symm

end Conj

open DaggerCategory

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [AdmitsFusion ℂ C] [DaggerCategory C] [DaggerLinear C] [IsUnitaryFusion C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M] [DaggerLinear M] [IsUnitaryModuleCategory C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear ℂ N] [MonoidalLeftAction C N]
  [DaggerCategory N] [DaggerLinear N] [IsUnitaryModuleCategory C N]
  (G : M ⥤ N) [G.LeftLinear C]

section Full
variable (C) [G.Full]

/-- The endomorphism `t` of `c ⊙ m` with `G t = μₗ† ≫ μₗ`, for a full module functor `G`. -/
noncomputable def actionGram (c : C) (m : M) : c ⊙ₗ m ⟶ c ⊙ₗ m :=
  G.preimage (dagger (μₗ G c m) ≫ μₗ G c m)

omit [Preadditive C] [Linear ℂ C] [AdmitsFusion ℂ C] [DaggerCategory C] [DaggerLinear C] [IsUnitaryFusion C]
  [Preadditive M] [Linear ℂ M] [DaggerCategory M] [DaggerLinear M] [IsUnitaryModuleCategory C M]
  [IsUnitaryModuleCategory C N] [Preadditive N] [Linear ℂ N] [DaggerLinear N] in
/-- The image of `actionGram` is `μₗ† ≫ μₗ`. -/
theorem map_actionGram (c : C) (m : M) :
    G.map (actionGram C G c m) = dagger (μₗ G c m) ≫ μₗ G c m :=
  G.map_preimage _

end Full

/-- A module dagger functor becomes a unitary module functor by conjugating
with a positive natural family. The functor need not be full or faithful. -/
theorem exists_unitary_leftLinear_conjFunctor (hG : CatLib.Unitary.PreservesDagger G) :
    ∃ w : ∀ m, G.obj m ≅ G.obj m, CatLib.Unitary.PreservesDagger (conjFunctor G w) ∧
      ∀ (c : C) (m : M), dagger (μₗ (conjFunctor G w) c m) = δₗ (conjFunctor G w) c m := by
  let := IsUnitaryFusion.admitsCStarNorm C
  let := AdmitsCStarNorm.toCStarCategory C
  let := AdmitsMultitensor.rigidCategory ℂ C
  let := AdmitsFusion.withDuals ℂ C
  let := UnitaryFusionCategory.ofExisting C
  have : AdmitsLocallyFinite ℂ N := IsModuleCategory.toAdmitsLocallyFinite (C := C)
  have : HasSimpleBiproducts N := (IsUnitaryModuleCategory.finite_semisimple (C := C)).2
  have := IsUnitaryModuleCategory.positive (C := C) (M := N)
  let := IsSemisimpleCStarCategory.of_isCStarCat N
  let := AdmitsCStarNorm.toCStarCategory N
  have : ∀ m, FiniteDimensional ℂ (G.obj m ⟶ G.obj m) :=
    fun m => AdmitsLocallyFinite.finite_hom (k := ℂ) _ _
  obtain ⟨b, _, hb⟩ := unitary_lineators_of_dagger (C := C) G hG
  let w (m : M) := b.app m
  have conj : ∀ {m n : M} (f : m ⟶ n), (conjFunctor G w).map f = G.map f := by
    intro m n f
    change b.inv.app m ≫ G.map f ≫ b.hom.app n = _
    rw [b.hom.naturality, Iso.inv_hom_id_app_assoc]
  refine ⟨w, ?_, ?_⟩
  · intro X Y f
    exact (conj (dagger f)).trans ((hG f).trans (congrArg dagger (conj f)).symm)
  intro c m
  have e := hb c m
  change dagger (c ⊴ₗ (w m).inv ≫ μₗ G c m ≫ (w (c ⊙ₗ m)).hom) =
    ((w (c ⊙ₗ m)).inv ≫ δₗ G c m) ≫ c ⊴ₗ (w m).hom at e
  rw [Category.assoc] at e
  exact e

/-- **A module functor between C*-module categories is isomorphic, as
a module functor, to a unitary one.** -/
theorem exists_iso_unitary_leftLinear (F : M ⥤ N) [F.LeftLinear C] :
    ∃ (G : M ⥤ N) (_ : G.LeftLinear C) (i : F ≅ G), G.Additive ∧ G.Linear ℂ ∧
      CatLib.Unitary.PreservesDagger G ∧
      (∀ (c : C) (m : M), dagger (μₗ G c m) = δₗ G c m) ∧
      IsModuleNatTrans C i.hom := by
  have := AdmitsLocallyFinite.hasFiniteBiproducts ℂ C
  have := Limits.hasBinaryBiproducts_of_finite_biproducts C
  obtain ⟨ha, hl⟩ := ActionLinear.automatic ℂ C F
  have : AdmitsLocallyFinite ℂ M := IsModuleCategory.toAdmitsLocallyFinite (C := C)
  have : HasSimpleBiproducts M := (IsUnitaryModuleCategory.finite_semisimple (C := C)).2
  have : AdmitsLocallyFinite ℂ N := IsModuleCategory.toAdmitsLocallyFinite (C := C)
  have : HasSimpleBiproducts N := (IsUnitaryModuleCategory.finite_semisimple (C := C)).2
  have := IsUnitaryModuleCategory.positive (C := C) (M := M)
  have := IsUnitaryModuleCategory.positive (C := C) (M := N)
  obtain ⟨w₁, h₁⟩ := exists_isDaggerFunctor_conjFunctor F
  have : (conjFunctor F w₁).Additive := Functor.additive_of_iso (conjFunctorIso F w₁)
  have : (conjFunctor F w₁).Linear ℂ := Functor.linear_of_iso ℂ (conjFunctorIso F w₁)
  obtain ⟨w₂, h₂, h₃⟩ := exists_unitary_leftLinear_conjFunctor (C := C) (conjFunctor F w₁) h₁
  refine ⟨conjFunctor (conjFunctor F w₁) w₂, inferInstance,
    conjFunctorIso F w₁ ≪≫ conjFunctorIso (conjFunctor F w₁) w₂,
    Functor.additive_of_iso (conjFunctorIso (conjFunctor F w₁) w₂),
    Functor.linear_of_iso ℂ (conjFunctorIso (conjFunctor F w₁) w₂), h₂, h₃, fun c m => ?_⟩
  rw [Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app, actionHomRight_comp, Category.assoc,
    reassoc_of% (μₗ_comp_conjFunctorIso C F w₁ c m), ← μₗ_comp_conjFunctorIso]

end CatLib.TensorCategory
