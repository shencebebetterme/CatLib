/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:32:05 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.GeneratorColumns
public import CatLib.TensorCategory.Module.InternalHomModuleFunctor

/-! # The module structure of the projective Hom equivalence

In the situation of EGNO 7.12.20 the columns give the comparison
`v ⊗ f ↦ c(V,v) ≫ V ⊴ f`. Covariance is exactly the intertwining
condition. Naturality, associativity and unitality of the columns give
the three corresponding axioms of the module functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear
open scoped TensorProduct MonoidalLeftAction ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {k : Type u} [Field k] {G : Type v} [Group G] {H : Subgroup G}
    (ψ : H → H → kˣ) {M : Type w} [Category.{u} M] [Abelian M] [Linear k M]
    [MonoidalLeftAction (FDRep k G) M] [LinearModuleCategory (FDRep k G) M k]
    (U : M) (t : Module.Basis H k (U ⟶ U))
    (one : t 1 = 𝟙 U) (mul : ∀ g h, t g ≫ t h = (ψ g h : k) • t (g * h))
    (c : ∀ V : FDRep k G, V →ₗ[k] (U ⟶ V ⊙ₗ U))
    (natural : ∀ {V W : FDRep k G} (p : V ⟶ W) (v : V), c V v ≫ p ⊵ₗ U = c W (p.hom.hom.hom v))
    (assoc : ∀ (V W : FDRep k G) (v : V) (w : W),
      c (V ⊗ W) (v ⊗ₜ[k] w) ≫ (αₗ V W U).hom = c V v ≫ V ⊴ₗ c W w)
    (unit : c (𝟙_ (FDRep k G)) (1 : k) ≫ (λₗ[FDRep k G] U).hom = 𝟙 U)
    (covariance : ∀ (g : H) (V : FDRep k G) (v : V),
      t g ≫ c V v = c V (V.ρ g.val v) ≫ V ⊴ₗ t g)
    (split : ∀ V : FDRep k G, ∃ r : Fin (Module.finrank k V) → (V ⊙ₗ U ⟶ U),
      (∀ (v : V) i, c V v ≫ r i = (Module.finBasis k V).coord i v • 𝟙 U) ∧
      ∑ i, r i ≫ c V (Module.finBasis k V i) = 𝟙 _)

local notation "F" => homFunctor ψ U t one mul

/-- The diagonal action on the tensor product is carried to precomposition by `t g`. -/
def homFunctorLineator (V : FDRep k G) (X : M) : V ⊙ₗ (F).obj X ⟶ (F).obj (V ⊙ₗ X) where
  hom := ModuleCat.ofHom (columnMap c V X)
  comm g z := by
    let L := columnMap c V X
    suffices eq : L ∘ₗ (V ⊙ₗ (F).obj X).ρ g = ((F).obj (V ⊙ₗ X)).ρ g ∘ₗ L from
      LinearMap.congr_fun eq z
    refine TensorProduct.ext' fun v f => ?_
    change c V (V.ρ g.val v) ≫ V ⊴ₗ (t g ≫ f) = t g ≫ c V v ≫ V ⊴ₗ f
    rw [← Category.assoc (t g), covariance, Category.assoc, actionHomRight_comp]

local notation "L" => homFunctorLineator ψ U t one mul c covariance

/-- The module functor structure compares action on either side using the given columns. -/
@[instance_reducible] def homFunctorLeftLinear [Projective U] (sep : IsSeparator U) :
    (F).LeftLinear (FDRep k G) := by
  letI : (F).LaxLeftLinear (FDRep k G) := {
    μₗ V X := L V X
    μₗ_naturality_left := by
      intro V W p X
      apply hom_ext
      apply ModuleCat.hom_ext
      refine TensorProduct.ext' fun v f => ?_
      change c W (p.hom.hom.hom v) ≫ W ⊴ₗ f = (c V v ≫ V ⊴ₗ f) ≫ p ⊵ₗ X
      rw [← natural, Category.assoc, Category.assoc, action_exchange]
    μₗ_naturality_right := by
      intro V X Y f
      apply hom_ext
      exact (columnComparison c V).naturality f
    μₗ_associativity := by
      intro V W X
      apply hom_ext
      apply ModuleCat.hom_ext
      refine TensorProduct.ext_threefold fun v w f => ?_
      change (c (V ⊗ W) (v ⊗ₜ[k] w) ≫ (V ⊗ W) ⊴ₗ f) ≫ (αₗ V W X).hom =
        c V v ≫ V ⊴ₗ (c W w ≫ W ⊴ₗ f)
      rw [Category.assoc, tensor_actionHomRight, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, ← Category.assoc, assoc, Category.assoc,
        actionHomRight_comp]
    μₗ_unitality := by
      intro X
      apply hom_ext
      apply ModuleCat.hom_ext
      refine TensorProduct.ext' fun r f => ?_
      change r • f = (c (𝟙_ (FDRep k G)) r ≫ (𝟙_ (FDRep k G)) ⊴ₗ f) ≫ (λₗ[FDRep k G] X).hom
      have cr : c (𝟙_ (FDRep k G)) r = r • c (𝟙_ (FDRep k G)) (1 : k) := by
        rw [← map_smul]
        exact congrArg _ (mul_one r).symm
      rw [Category.assoc, ← actionUnitIso_hom_naturality, ← Category.assoc, cr,
        Linear.smul_comp, unit, Linear.smul_comp, Category.id_comp] }
  letI (V : FDRep k G) (X : M) : IsIso (μₗ (F) V X) := by
    let := columnComparison_isIso t c covariance split sep V
    let : IsIso ((forget ψ).map (L V X)) :=
      inferInstanceAs (IsIso ((columnComparison c V).app X))
    exact isIso_of_reflects_iso (L V X) (forget ψ)
  exact ModuleInternalHom.leftLinearOfIsIso (F)

/-- Recover the original module category as projective representations, with the
standard `Rep(G)`-action by restriction and tensor product. -/
def homModuleEquivalence [Projective U] (sep : IsSeparator U) :
    ModuleEquivalence (FDRep k G) M (ProjectiveRep ψ) where
  toFunctor := F
  linear := homFunctorLeftLinear ψ U t one mul c natural assoc unit covariance split sep
  isEquivalence := homFunctor_isEquivalence ψ U t one mul sep

end CatLib.ProjectiveRep
