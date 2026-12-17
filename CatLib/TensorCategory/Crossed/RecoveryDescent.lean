/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:07:24 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.RecoveryColumns

/-! # Equivariance of the projection formula under a regular scalar change

The two functors from the equivariantization to equivariant modules are
the free-module comparison and equivariantization of the recovered tensor
equivalence. Their projection formula isomorphism respects the actions.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject

open CategoryTheory MonoidalCategory CategoricalGroupAction Limits CentralMonObj
open Functor.LaxMonoidal Functor.OplaxMonoidal GaloisAlgebra
open scoped CentralMonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {G C : Type*} [Group G] [Finite G] [Category* C] [CategoricalGroupAction G C]
    [Abelian C] [MonoidalCategory C] [MonoidalGroupAction G C] [RigidCategory C]
    [MonoidalPreadditive C]
    {B : Mon (EquivariantObject G C)} [CentralMonObj B.X]
    (e : BaseChange (𝟭 (EquivariantObject G C)) (regularAlgebra G C) B)
    (σ : G →* End B) (h : e.Intertwines (regularRightTranslation G C) σ)

local notation "E" => EquivariantObject G C
local notation "a" => coinductionAdjunction G C
local notation "I" => induction G C
local notation "R" => regularAlgebra G C
local notation "J" => CategoryTheory.Equivalence.functor (recovery G C)
local notation "P" => ((J) ⋙ e.functor)
local notation "T" => rightModuleMonad B.X
local notation "ρ" => regularRightTranslation G C

@[reassoc] theorem freeRecoveryIso_tensorator (X Y : E) :
    ((freeRecoveryIso e X).hom ⊗ₘ (freeRecoveryIso e Y).hom) ≫
      μ P X.obj Y.obj = μ (T).free X Y ≫ (freeRecoveryIso e (X ⊗ Y)).hom := by
  apply (cancel_epi (δ (T).free X Y)).mp
  rw [Functor.Monoidal.δ_μ_assoc, freeRecoveryIso_tensor]

/-- Recovery using a specified realization of the regular algebra. -/
def recoveryOver :
    letI := GaloisAlgebra.action B σ
    ModuleEquivalence (Discrete G) C (RightModules B.X) := by
  letI := regularModuleAction G C
  letI := GaloisAlgebra.action B σ
  exact {
    toModuleFunctor := (recoveryEquivariant G C).toModuleFunctor.comp
      (e.equivariantFunctor ρ σ h)
    isEquivalence := inferInstanceAs (P).IsEquivalence }

@[instance_reducible] def recoveryOverMonoidal :
    letI := GaloisAlgebra.action B σ
    (recoveryOver e σ h).toFunctor.Monoidal := inferInstanceAs (P).Monoidal

theorem recoveryOver_lineator_monoidal [IsCentralAction B σ] (g : G) :
    letI := GaloisAlgebra.action B σ
    letI := monoidalAction B σ
    letI := recoveryOverMonoidal e σ h
    (lineatorIso (recoveryOver e σ h).toFunctor g).hom.IsMonoidal := by
  let := GaloisAlgebra.action B σ
  let := monoidalAction B σ
  let := regularModuleAction G C
  let := regularModuleMonoidalAction G C
  let F := (recoveryEquivariant G C).toModuleFunctor
  let H := e.equivariantFunctor ρ σ h
  let : F.toFunctor.Monoidal := (inferInstance : (J).Monoidal)
  let : H.toFunctor.Monoidal := (inferInstance : e.functor.Monoidal)
  exact lineatorIso_comp_monoidal F H g (recovery_equivariant_monoidal G C g)
    (e.lineator_monoidal ρ σ h g)

/-- The projection formula commutes with the simultaneous actions, since
its value on generators is fixed after the shift. -/
theorem freeRecoveryIso_equivariant (Z : E) (g : G) :
    letI := GaloisAlgebra.action B σ
    (freeIso B σ Z g).hom ≫ (freeRecoveryIso e Z).hom =
      (twist B σ g).map (freeRecoveryIso e Z).hom ≫
        ((mapObject (recoveryOver e σ h).toModuleFunctor Z).u g).hom := by
  let := GaloisAlgebra.action B σ
  apply (cancel_epi (freeIso B σ Z g).inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply ((T).adj.homEquiv _ _).injective
  simp only [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk, Monad.Algebra.comp_f]
  change (T).η.app Z ≫ (freeRecoveryIso e Z).hom.f =
    (T).η.app Z ≫ Z ◁ actHom B σ g⁻¹ ≫ (freeRecoveryIso e Z).hom.f ≫
      (𝟙 _ ≫ inductionShift C g Z.obj) ≫ ((J).map (Z.u g).hom).f
  have hi : (T).η.app Z ≫ Z ◁ actHom B σ g⁻¹ = (T).η.app Z :=
    generators_fixed B σ Z g⁻¹
  erw [← Category.assoc ((T).η.app Z) (Z ◁ _), hi, Category.id_comp, recovery_map,
    freeRecoveryIso_generator, freeRecoveryIso_generator_assoc, coinduction_unit_shift]
  rfl

/-- Equivariant extension identifies the two recovery objects. -/
def equivariantFreeRecoveryIso (Z : E) :
    letI := GaloisAlgebra.action B σ
    (comparison B σ).obj Z ≅ mapObject (recoveryOver e σ h).toModuleFunctor Z := by
  letI := GaloisAlgebra.action B σ
  exact isoMk (freeRecoveryIso e Z) (freeRecoveryIso_equivariant e σ h Z)


private theorem braided_square {D : Type*} [Category* D] {P₀ Q₀ R₀ S₀ U₀ V₀ W₀ Z₀ : D}
    (i : P₀ ⟶ Q₀) [Epi i] (j : R₀ ⟶ S₀) (l : U₀ ⟶ V₀) (m : W₀ ⟶ Z₀)
    (t : P₀ ⟶ U₀) (t' : R₀ ⟶ W₀) (u : Q₀ ⟶ V₀) (u' : S₀ ⟶ Z₀)
    (b : P₀ ⟶ R₀) (b' : Q₀ ⟶ S₀) (c : U₀ ⟶ W₀) (c' : V₀ ⟶ Z₀)
    (ti : i ≫ u = t ≫ l) (tj : j ≫ u' = t' ≫ m)
    (nb : i ≫ b' = b ≫ j) (nc : c ≫ m = l ≫ c') (br : t ≫ c = b ≫ t') :
    u ≫ c' = b' ≫ u' := by
  apply (cancel_epi i).mp
  rw [← Category.assoc, ti, Category.assoc, ← nc, ← Category.assoc, br,
    Category.assoc, ← tj, ← Category.assoc b j, ← nb, Category.assoc]

/-- For a braided free-module comparison the equivariantized recovery
functor respects braidings with its original tensorator. -/
theorem recoveryOver_braiding [IsCentralAction B σ] [BraidedCategory (EquivariantObject G C)] :
    letI := GaloisAlgebra.action B σ
    letI := monoidalAction B σ
    letI := comparisonMonoidal B σ
    ∀ [BraidedCategory (EquivariantModules B σ)],
      (∀ X Y : E, μ (comparison B σ) X Y ≫ (comparison B σ).map (β_ X Y).hom =
        (β_ ((comparison B σ).obj X) ((comparison B σ).obj Y)).hom ≫ μ (comparison B σ) Y X) →
      ∀ X Y : E, μ P X.obj Y.obj ≫ (P).map (β_ X Y).hom.hom =
        (β_ (mapObject (recoveryOver e σ h).toModuleFunctor X)
          (mapObject (recoveryOver e σ h).toModuleFunctor Y)).hom.hom ≫ μ P Y.obj X.obj := by
  let := GaloisAlgebra.action B σ
  let := monoidalAction B σ
  let := comparisonMonoidal B σ
  intro braid eq X Y
  let M := mapObject (recoveryOver e σ h).toModuleFunctor
  let Q := comparison B σ
  let j (Z : E) := freeRecoveryIso e Z
  have nat := congrArg Hom.hom (BraidedCategory.braiding_naturality
    (equivariantFreeRecoveryIso e σ h X).hom (equivariantFreeRecoveryIso e σ h Y).hom)
  change ((j X).hom ⊗ₘ (j Y).hom) ≫ (β_ (M X) (M Y)).hom.hom =
    (β_ (Q.obj X) (Q.obj Y)).hom.hom ≫ ((j Y).hom ⊗ₘ (j X).hom) at nat
  have t : μ (T).free X Y ≫ (T).free.map (β_ X Y).hom =
      (β_ (Q.obj X) (Q.obj Y)).hom.hom ≫ μ (T).free Y X := congrArg Hom.hom (eq X Y)
  exact braided_square ((j X).hom ⊗ₘ (j Y).hom) ((j Y).hom ⊗ₘ (j X).hom)
    (j (X ⊗ Y)).hom (j (Y ⊗ X)).hom (μ (T).free X Y) (μ (T).free Y X)
    (μ P X.obj Y.obj) (μ P Y.obj X.obj) (β_ (Q.obj X) (Q.obj Y)).hom.hom
    (β_ (M X) (M Y)).hom.hom ((T).free.map (β_ X Y).hom) ((P).map (β_ X Y).hom.hom)
    (freeRecoveryIso_tensorator e X Y) (freeRecoveryIso_tensorator e Y X) nat
    (freeRecoveryIso_natural e (β_ X Y).hom) t

end CatLib.EquivariantObject
