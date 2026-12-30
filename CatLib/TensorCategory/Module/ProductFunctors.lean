/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:10:22 +08:00
-/
module

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/

public import CatLib.TensorCategory.Module.ProductAction
public import CatLib.TensorCategory.Module.LineatorHom

/-! # Module functors into and out of a product

Pairing and projection use the componentwise action. The same operations
for right actions follow by passing to the monoidal opposite.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleDirectSum

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.LeftLinear
open MonoidalOpposite

set_option backward.isDefEq.respectTransparency false

variable {C T M N : Type*} [Category* C] [Category* T] [Category* M] [Category* N]
    [MonoidalCategory C]

section Left

variable [MonoidalLeftAction C T] [MonoidalLeftAction C M] [MonoidalLeftAction C N]

/-- Two functors out of a common module category define a functor into the product. -/
def pair (F : ModuleFunctor C T M) (G : ModuleFunctor C T N) :
    ModuleFunctor C T (M × N) where
  toFunctor := F.toFunctor.prod' G.toFunctor
  linear := ModuleLineator.ofTensorHom _ (fun c t =>
    (μₗIso F.toFunctor c t).prod (μₗIso G.toFunctor c t))
    (fun f t => Prod.hom_ext (μₗ_naturality_left F.toFunctor f t)
      (μₗ_naturality_left G.toFunctor f t))
    (fun c _ _ f => Prod.hom_ext (μₗ_naturality_right F.toFunctor c f)
      (μₗ_naturality_right G.toFunctor c f))
    (fun c d t => Prod.hom_ext (μₗ_associativity F.toFunctor c d t)
      (μₗ_associativity G.toFunctor c d t))

/-- Zero-valued functors are module functors when the action preserves these zeros. -/
def ofZero (F : T ⥤ M) (h : ∀ t, IsZero (F.obj t))
    (act : ∀ (c : C) t, IsZero (c ⊙ₗ F.obj t)) : ModuleFunctor C T M where
  toFunctor := F
  linear := ModuleLineator.ofTensorHom F (fun c t => (act c t).iso (h _))
    (fun _ _ => (h _).eq_of_tgt _ _)
    (fun _ _ _ _ => (h _).eq_of_tgt _ _)
    (fun _ _ _ => (h _).eq_of_tgt _ _)

variable (C M N)

/-- Projection to the first factor has identity lineators. -/
def fst : ModuleFunctor C (M × N) M where
  toFunctor := CategoryTheory.Prod.fst M N
  linear := ModuleLineator.ofTensorHom _ (fun _ _ => Iso.refl _)
    (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun c d t => by
      change 𝟙 _ ≫ (αₗ c d t.1).hom = (αₗ c d t.1).hom ≫ c ⊴ₗ 𝟙 _ ≫ 𝟙 _
      simp)

/-- Projection to the second factor has identity lineators. -/
def snd : ModuleFunctor C (M × N) N where
  toFunctor := CategoryTheory.Prod.snd M N
  linear := ModuleLineator.ofTensorHom _ (fun _ _ => Iso.refl _)
    (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun c d t => by
      change 𝟙 _ ≫ (αₗ c d t.2).hom = (αₗ c d t.2).hom ≫ c ⊴ₗ 𝟙 _ ≫ 𝟙 _
      simp)


variable (T)

/-- The pairing acts componentwise on module transformations. -/
def pairing : ModuleFunctor C T M × ModuleFunctor C T N ⥤ ModuleFunctor C T (M × N) where
  obj F := pair F.1 F.2
  map f := ⟨f.1.hom.prod' f.2.hom,
    fun c t => Prod.hom_ext (f.1.comm c t) (f.2.comm c t)⟩
  map_id _ := ModuleFunctor.Hom.ext (NatTrans.ext rfl)
  map_comp _ _ := ModuleFunctor.Hom.ext (NatTrans.ext rfl)

/-- A module transformation into a product is determined by its components. -/
def pairingFullyFaithful : (pairing C T M N).FullyFaithful where
  preimage f :=
    (⟨Functor.whiskerRight f.hom (CategoryTheory.Prod.fst M N),
      fun c t => congrArg Prod.fst (f.comm c t)⟩,
     ⟨Functor.whiskerRight f.hom (CategoryTheory.Prod.snd M N),
      fun c t => congrArg Prod.snd (f.comm c t)⟩)
  map_preimage _ := ModuleFunctor.Hom.ext (NatTrans.ext rfl)
  preimage_map _ := Prod.hom_ext
    (ModuleFunctor.Hom.ext (NatTrans.ext rfl))
    (ModuleFunctor.Hom.ext (NatTrans.ext rfl))

/-- Projecting a module functor and pairing its projections recovers that functor. -/
def pairProjections (F : ModuleFunctor C T (M × N)) :
    pair (F.comp (fst C M N)) (F.comp (snd C M N)) ≅ F :=
  ModuleFunctor.isoMk (Iso.refl F.toFunctor)
    (fun c t => by
      change ((𝟙 _ ≫ (μₗ F.toFunctor c t).1, 𝟙 _ ≫ (μₗ F.toFunctor c t).2) : _ ⟶ _) ≫
          𝟙 _ = c ⊴ₗ 𝟙 _ ≫ μₗ F.toFunctor c t
      simp)
    (fun c t => by
      change μₗ F.toFunctor c t ≫ 𝟙 _ = c ⊴ₗ 𝟙 _ ≫
        ((𝟙 _ ≫ (μₗ F.toFunctor c t).1, 𝟙 _ ≫ (μₗ F.toFunctor c t).2) : _ ⟶ _)
      simp)

/-- The product of two module categories represents pairs of module functors.
No additive or exactness conditions are needed. -/
def pairingEquivalence : ModuleFunctor C T M × ModuleFunctor C T N ≌
    ModuleFunctor C T (M × N) := by
  let ff := pairingFullyFaithful C T M N
  letI := ff.full
  letI := ff.faithful
  letI : (pairing C T M N).EssSurj :=
    ⟨fun F => ⟨(F.comp (fst C M N), F.comp (snd C M N)), ⟨pairProjections C T M N F⟩⟩⟩
  letI : (pairing C T M N).IsEquivalence := {}
  exact (pairing C T M N).asEquivalence

end Left

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

/-- The componentwise right action is the left product action over the monoidal opposite. -/
scoped instance rightAction [MonoidalRightAction C M] [MonoidalRightAction C N] :
    MonoidalRightAction C (M × N) :=
  MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction C (M × N)

end CatLib.ModuleDirectSum
