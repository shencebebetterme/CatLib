/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:01:34 +08:00
-/
module

public import CatLib.FusionCategory.DualUnit

/-! # Schur's lemma for fully faithful module functors

On an indecomposable split semisimple module category, module endomorphisms
of a fully faithful module functor are scalar. In particular any two
module-natural isomorphisms from such a functor differ by a single unit
of the field. This is the scalarity step for lifted pentagons.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
open Functor.LaxLeftLinear
namespace CatLib.ModuleFunctor
set_option backward.isDefEq.respectTransparency false

variable {B M N : Type*} [Category* B] [MonoidalCategory B]
  [Category* M] [Category* N] [MonoidalLeftAction B M] [MonoidalLeftAction B N]
  {F : ModuleFunctor B M N} [F.toFunctor.Full] [F.toFunctor.Faithful]

/-- Pull a module endomorphism of `F` back to a module endomorphism of `𝟭 M`. -/
def pullEnd (t : F ⟶ F) : ModuleFunctor.id B M ⟶ ModuleFunctor.id B M where
  hom := {
    app := fun m => F.toFunctor.preimage (t.hom.app m)
    naturality := by
      intro m n f
      change f ≫ F.toFunctor.preimage (t.hom.app n) = F.toFunctor.preimage (t.hom.app m) ≫ f
      apply F.toFunctor.map_injective
      rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
      exact t.hom.naturality f }
  comm X m := by
    change 𝟙 _ ≫ F.toFunctor.preimage (t.hom.app (X ⊙ₗ m)) =
      X ⊴ₗ F.toFunctor.preimage (t.hom.app m) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    apply F.toFunctor.map_injective
    apply (cancel_epi (μₗ F.toFunctor X m)).mp
    rw [Functor.map_preimage, t.comm X m, ← μₗ_naturality_right, Functor.map_preimage]

variable (k : Type*) [Field k] [IsAlgClosed k] [Abelian M] [Linear k M]
  [∀ X : B, (actionLeft M X).Linear k] [LocallyFinite k M] [Nonempty (SimpleClass M)]
  [Preadditive N] [Linear k N] [F.toFunctor.Linear k]

/-- Every module endomorphism of a fully faithful linear module functor on
an indecomposable semisimple module category acts by a common scalar. -/
theorem end_scalar (irr : IsIndecomposableSemisimpleAction (C := B) (M := M))
    (ss : ∀ m : M, IsFiniteSemisimple m) (t : F ⟶ F) :
    ∃ r : k, ∀ m, t.hom.app m = r • 𝟙 (F.toFunctor.obj m) := by
  obtain ⟨r, h, _⟩ := id_end_scalar k irr ss (pullEnd t)
  refine ⟨r, fun m => ?_⟩
  have e := congrArg F.toFunctor.map (show F.toFunctor.preimage (t.hom.app m) = r • 𝟙 m from h m)
  rwa [Functor.map_preimage, Functor.map_smul, F.toFunctor.map_id] at e

/-- Two module-natural isomorphisms with fully faithful source have a
single scalar ratio `p_m = r • q_m` for all `m`, with `r ∈ kˣ`. -/
theorem iso_ratio_scalar (irr : IsIndecomposableSemisimpleAction (C := B) (M := M))
    (ss : ∀ m : M, IsFiniteSemisimple m) {H : ModuleFunctor B M N} (p q : F ≅ H) :
    ∃ r : kˣ, ∀ m, p.hom.hom.app m = r • q.hom.hom.app m := by
  obtain ⟨r,h⟩ := end_scalar k irr ss (p.hom ≫ q.inv)
  have eq (m : M) : p.hom.hom.app m = r • q.hom.hom.app m := by
    have e := congrArg (· ≫ q.hom.hom.app m) (h m)
    change (p.hom.hom.app m ≫ q.inv.hom.app m) ≫ q.hom.hom.app m = _ at e
    have inv : q.inv.hom.app m ≫ q.hom.hom.app m = 𝟙 _ :=
      NatTrans.congr_app (congrArg Hom.hom q.inv_hom_id) m
    rwa [Category.assoc, inv, Category.comp_id, Linear.smul_comp, Category.id_comp] at e
  have ne : r ≠ 0 := by
    intro hz
    let i := Classical.choice (inferInstance : Nonempty (SimpleClass M))
    have hi : p.hom.hom.app i.rep ≫ p.inv.hom.app i.rep = 𝟙 _ :=
      NatTrans.congr_app (congrArg Hom.hom p.hom_inv_id) _
    rw [eq, hz, zero_smul, zero_comp] at hi
    apply id_nonzero i.rep
    apply F.toFunctor.map_injective
    rw [F.toFunctor.map_id, ← hi]
    simp
  exact ⟨Units.mk0 r ne, eq⟩

end CatLib.ModuleFunctor
