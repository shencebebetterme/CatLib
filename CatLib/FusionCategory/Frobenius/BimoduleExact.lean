/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:18:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FreeBimodule
public import CatLib.CategoryTheory.Abelian.ConservativeFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Group.TransferInstance

/-! # Exactness detected on the underlying object of a bimodule

The category of internal bimodules is abelian over a preadditive
monoidal abelian category if the two relevant tensor translations
preserve finite colimits. The underlying object functor creates finite
limits and colimits and detects exactness. No duals are needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] (A B : Mon C)
local notation "U" => Bimod.forget A (B := B)

theorem bimod_forget_faithful : (U).Faithful where
  map_injective := fun h ↦ Bimod.hom_ext _ _ h

theorem bimod_forget_conservative : (U).ReflectsIsomorphisms where
  reflects {P Q} f h := by
    let : IsIso f.hom := h
    exact inferInstanceAs (IsIso (Bimod.isoOfIso (P := P) (Q := Q) (asIso f.hom)
      f.left_act_hom f.right_act_hom).hom)

/-- The two module monads create arbitrary limits of underlying diagrams. -/
@[instance_reducible] def bimod_forget_createsLimits (J : Type*) [Category* J] :
    CreatesLimitsOfShape J (U) :=
  (inferInstance : CreatesLimitsOfShape J
    ((Bimodule.actionModuleEquivalence A B).functor ⋙
      (leftActionMonad (RightModules B.X) A.X).forget ⋙ (rightModuleMonad B.X).forget))

@[instance_reducible] def bimod_forget_createsFiniteLimits : CreatesFiniteLimits (U) where
  createsFiniteLimits J _ _ := bimod_forget_createsLimits A B J

@[instance_reducible] def bimod_forget_createsFiniteColimits [HasFiniteColimits C]
    [PreservesFiniteColimits (tensorLeft A.X)] [PreservesFiniteColimits (tensorRight B.X)] :
    CreatesFiniteColimits (U) where
  createsFiniteColimits J _ _ := bimod_forget_creates A B J

section Additive
variable [Preadditive C] [MonoidalPreadditive C]

/-- Intertwiners form an additive subgroup of the ambient Hom space. -/
def bimodHomSubgroup (P Q : Bimod A B) : AddSubgroup (P.X ⟶ Q.X) where
  carrier := {f | P.actLeft ≫ f = A.X ◁ f ≫ Q.actLeft ∧
    P.actRight ≫ f = f ▷ B.X ≫ Q.actRight}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    constructor
    · rw [Preadditive.comp_add, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
        hf.1, hg.1]
    · rw [Preadditive.comp_add, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
        hf.2, hg.2]
  neg_mem' {f} hf := by
    constructor
    · have h : A.X ◁ (-f) = -(A.X ◁ f) := (tensorLeft A.X).map_neg (f := f)
      rw [Preadditive.comp_neg, h, Preadditive.neg_comp, hf.1]
    · have h : (-f) ▷ B.X = -(f ▷ B.X) := (tensorRight B.X).map_neg (f := f)
      rw [Preadditive.comp_neg, h, Preadditive.neg_comp, hf.2]

def bimodHomEquiv (P Q : Bimod A B) : (P ⟶ Q) ≃ bimodHomSubgroup A B P Q where
  toFun f := ⟨f.hom, f.left_act_hom, f.right_act_hom⟩
  invFun f := ⟨f.val, f.property.1, f.property.2⟩

/-- Addition of bimodule maps is addition of their underlying maps. -/
@[instance_reducible] def bimodPreadditive : Preadditive (Bimod A B) where
  homGroup P Q := (bimodHomEquiv A B P Q).addCommGroup
  add_comp _ _ _ f g h := Bimod.hom_ext _ _ (Preadditive.add_comp _ _ _ f.hom g.hom h.hom)
  comp_add _ _ _ f g h := Bimod.hom_ext _ _ (Preadditive.comp_add _ _ _ f.hom g.hom h.hom)

attribute [local instance] bimodPreadditive

theorem bimod_forget_additive : (U).Additive where
  map_add := by intros; rfl

end Additive

attribute [local instance] bimod_forget_conservative bimod_forget_faithful
  bimod_forget_createsFiniteLimits bimod_forget_createsFiniteColimits

variable [Abelian C] [MonoidalPreadditive C]
    [PreservesFiniteColimits (tensorLeft A.X)] [PreservesFiniteColimits (tensorRight B.X)]

/-- The category of bimodules is abelian for right exact tensor translations. -/
@[instance_reducible] def bimodAbelian : Abelian (Bimod A B) := by
  let := bimodPreadditive A B
  let := bimod_forget_additive A B
  let := hasFiniteLimits_of_hasLimitsLimits_of_createsFiniteLimits (U)
  let := hasFiniteColimits_of_hasColimits_of_createsFiniteColimits (U)
  exact abelianOfConservativeFunctor (U)

attribute [local instance] bimodAbelian bimod_forget_additive

theorem bimod_exact_iff (S : ShortComplex (Bimod A B)) :
    S.Exact ↔ (S.map (U)).Exact :=
  (S.exact_map_iff_of_faithful (U)).symm

theorem bimod_shortExact_iff (S : ShortComplex (Bimod A B)) :
    S.ShortExact ↔ (S.map (U)).ShortExact := by
  refine ⟨fun h ↦ h.map_of_exact _, fun h ↦ ?_⟩
  exact ShortComplex.ShortExact.mk' ((bimod_exact_iff A B S).mpr h.exact)
    ((U).mono_of_mono_map h.mono_f) ((U).epi_of_epi_map h.epi_g)

end CatLib.Frobenius.Hochschild
