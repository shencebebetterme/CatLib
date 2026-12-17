/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:26:36 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.Basic
public import Mathlib.CategoryTheory.Linear.Yoneda
public import CatLib.RepresentationTheory.Projective.Presentation

/-! # Reconstruction of projective representations (EGNO 7.12.20)

Let `U` be a projective separator with an endomorphism basis indexed by
a group `H`. If the basis multiplies with multiplier `ψ` in diagrammatic
order, then precomposition makes `Hom(U,X)` a left projective representation
with exactly that multiplier. This functor is an equivalence. Neither
semisimplicity nor an invertibility assumption on the group order is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep

open CategoryTheory Limits
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

universe u v w
variable {k : Type u} [Field k] {H : Type v} [Group H] (ψ : H → H → kˣ)
    {M : Type w} [Category.{u} M] [Abelian M] [Linear k M]
    [∀ X Y : M, FiniteDimensional k (X ⟶ Y)]
    (U : M) (t : Module.Basis H k (U ⟶ U))
    (one : t 1 = 𝟙 U) (mul : ∀ g h, t g ≫ t h = (ψ g h : k) • t (g * h))

/-- Precomposition by a basis element is the corresponding projective operator. -/
def homObject (X : M) : ProjectiveRep ψ where
  V := ModuleCat.of k (U ⟶ X)
  ρ g := Linear.leftComp k X (t g)
  ρ_one := by
    apply LinearMap.ext
    intro f
    change t 1 ≫ f = f
    rw [one, Category.id_comp]
  ρ_mul g h := by
    apply LinearMap.ext
    intro f
    change t g ≫ t h ≫ f = (ψ g h : k) • (t (g * h) ≫ f)
    rw [← Category.assoc, mul, Linear.smul_comp]

/-- The projective representation functor represented by `U`. -/
def homFunctor : M ⥤ ProjectiveRep ψ where
  obj := homObject ψ U t one mul
  map p := {
    hom := ModuleCat.ofHom (Linear.rightComp k U p)
    comm g f := Category.assoc (t g) f p }
  map_id _ := hom_ext (ModuleCat.hom_ext (LinearMap.ext fun f => Category.comp_id f))
  map_comp p q := hom_ext (ModuleCat.hom_ext (LinearMap.ext fun f => (Category.assoc f p q).symm))

local notation "F" => homFunctor ψ U t one mul

@[simp] theorem homFunctor_ρ (X : M) (g : H) (f : U ⟶ X) :
    ((F).obj X).ρ g f = t g ≫ f := rfl

@[simp] theorem homFunctor_map_apply {X Y : M} (p : X ⟶ Y) (f : U ⟶ X) :
    ((F).map p).hom.hom f = f ≫ p := rfl

instance homFunctor_additive : (F).Additive where
  map_add := hom_ext (ModuleCat.hom_ext (LinearMap.ext fun _ => Preadditive.comp_add ..))

instance homFunctor_linear : (F).Linear k where
  map_smul _ _ := hom_ext (ModuleCat.hom_ext (LinearMap.ext fun _ => Linear.comp_smul ..))

/-- The underlying linear functor is the usual covariant Hom functor. -/
theorem homFunctor_forget : F ⋙ forget ψ = (linearCoyoneda k M).obj (Opposite.op U) := rfl

/-- Commutation with the basis operators implies commutation with every endomorphism. -/
theorem homFunctor_balanced {X Y : M} (r : (F).obj X ⟶ (F).obj Y)
    (a : U ⟶ U) (f : U ⟶ X) :
    r.hom.hom (a ≫ f) = a ≫ r.hom.hom f := by
  have h : r.hom.hom.comp (Linear.rightComp k U f) = Linear.rightComp k U (r.hom.hom f) := by
    apply t.ext
    intro g
    exact r.comm g f
  exact DFunLike.congr_fun h a

/-- A projective object suffices for essential surjectivity. -/
theorem homFunctor_essSurj [Projective U] : (F).EssSurj where
  mem_essImage V := by
    obtain ⟨X, i, hi⟩ := ProjectiveHom.realize_action ψ t one mul V.ρ V.ρ_one V.ρ_mul
    exact ⟨X, ⟨isoMk i.toModuleIso hi⟩⟩

/-- A projective separator reconstructs the category of projective representations. -/
theorem homFunctor_isEquivalence [Projective U] (sep : IsSeparator U) :
    (F).IsEquivalence where
  faithful := ⟨fun h => sep.def _ _ fun f => congrArg (fun r => r.hom.hom f) h⟩
  full := by
    have gen : GeneratesByFiniteSums U := fun X =>
      ⟨_, _, FiniteRightAdjoint.epi_basisDesc k U X sep⟩
    constructor
    intro X Y r
    obtain ⟨p, hp, _⟩ := TensorPresentation.existsUnique_desc U (𝟭 M) gen
      (X := X) (Y := Y) r.hom.hom.toAddMonoidHom (homFunctor_balanced ψ U t one mul r)
    exact ⟨p, hom_ext (ModuleCat.hom_ext (LinearMap.ext hp))⟩
  essSurj := homFunctor_essSurj ψ U t one mul

/-- The equivalence uses the specified Hom action on the nose. -/
def homEquivalence [Projective U] (sep : IsSeparator U) : M ≌ ProjectiveRep ψ := by
  let := homFunctor_isEquivalence ψ U t one mul sep
  exact (F).asEquivalence

end CatLib.ProjectiveRep
