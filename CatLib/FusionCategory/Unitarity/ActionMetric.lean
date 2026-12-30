/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:34:56 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.PositiveActionAverage
public import CatLib.CategoryTheory.Dagger.Polar.Iso
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-! # Invariant metrics on module dagger functors

Average the squares of the lineators on the **target** of a dagger functor.
Sliding computes their covariance directly. This argument does not lift
endomorphisms along the functor.

The naturality lemma for adjoint lineators is adapted from
quantum-topology 4934c65, Lean 4.35. Copyright 2026 Anthropic PBC. Apache-2.0.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory MonoidalLeftAction
namespace CatLib.TensorCategory

open DaggerCategory Functor.LaxLeftLinear Unitary.Modules
set_option backward.isDefEq.respectTransparency false
section
variable {C M N : Type*} [Category* C] [Category* M] [Category* N]
  [MonoidalCategory C] [DaggerCategory C] [DaggerCategory M] [DaggerCategory N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N] [DaggerAction C M] [DaggerAction C N]
  (G : M ⥤ N) [G.LeftLinear C]

/-- The adjoints of the lineators of a module dagger functor are natural. -/
theorem map_actionHom_comp_dagger_μₗ (hG : CatLib.Unitary.PreservesDagger G) {c c' : C} {m m' : M} (f : c ⟶ c')
    (g : m ⟶ m') :
    G.map (f ⊙ₗₘ g) ≫ dagger (μₗ G c' m') = dagger (μₗ G c m) ≫ (f ⊙ₗₘ G.map g) := by
  have h : (dagger f ⊙ₗₘ G.map (dagger g)) ≫ μₗ G c m =
      μₗ G c' m' ≫ G.map (dagger f ⊙ₗₘ dagger g) := by
    simp [actionHom_def]
  have h' := congrArg dagger h
  rw [dagger_comp, dagger_comp, Unitary.Modules.DaggerAction.dagger_actionHom, ← hG, ← hG,
    Unitary.Modules.DaggerAction.dagger_actionHom, dagger_dagger, dagger_dagger] at h'
  exact h'.symm

/-- The positive square of a lineator, on the action in the target. -/
def lineatorSquare (X : C) (m : M) : X ⊙ₗ G.obj m ⟶ X ⊙ₗ G.obj m :=
  μₗ G X m ≫ dagger (μₗ G X m)

variable (hG : Unitary.PreservesDagger G)
include hG

theorem lineatorSquare_natural {X Y : C} (f : X ⟶ Y) (m : M) :
    f ⊵ₗ G.obj m ≫ lineatorSquare G Y m = lineatorSquare G X m ≫ f ⊵ₗ G.obj m := by
  have h := map_actionHom_comp_dagger_μₗ G hG f (𝟙 m)
  simp only [actionHom_def, actionHomRight_id, Category.comp_id, G.map_id] at h
  rw [lineatorSquare, lineatorSquare, μₗ_naturality_left_assoc, h, Category.assoc]

theorem lineatorSquare_intertwine (X : C) {m n : M} (g : m ⟶ n) :
    X ⊴ₗ G.map g ≫ lineatorSquare G X n = lineatorSquare G X m ≫ X ⊴ₗ G.map g := by
  have h := map_actionHom_comp_dagger_μₗ G hG (𝟙 X) g
  simp only [actionHom_def, id_actionHomLeft, Category.id_comp] at h
  rw [lineatorSquare, lineatorSquare, μₗ_naturality_right_assoc, h, Category.assoc]

/-- The associativity identity for the square only uses unitarity of the
two action associators. -/
theorem lineatorSquare_tensor (X Y : C) (m : M) :
    X ⊴ₗ μₗ G Y m ≫ lineatorSquare G X (Y ⊙ₗ m) ≫ X ⊴ₗ dagger (μₗ G Y m) =
    (αₗ X Y (G.obj m)).inv ≫ lineatorSquare G (X ⊗ Y) m ≫ (αₗ X Y (G.obj m)).hom := by
  have u : X ⊴ₗ μₗ G Y m ≫ μₗ G X (Y ⊙ₗ m) =
      (αₗ X Y (G.obj m)).inv ≫ μₗ G (X ⊗ Y) m ≫ G.map (αₗ X Y m).hom := by
    rw [μₗ_associativity, Iso.inv_hom_id_assoc]
  have v := congrArg dagger u
  rw [dagger_comp, dagger_comp, dagger_comp, DaggerAction.acted, ← hG,
    DaggerAction.dagger_assoc, (DaggerAction.assoc X Y (G.obj m)).dagger_inv] at v
  rw [lineatorSquare, lineatorSquare, Category.assoc (μₗ G X _), v, ← Category.assoc, u]
  simp only [Category.assoc, ← G.map_comp_assoc, Iso.hom_inv_id, G.map_id,
    Category.id_comp]

end

end CatLib.TensorCategory

namespace CatLib.TensorCategory
open DaggerCategory Functor.LaxLeftLinear Unitary.Modules CStarCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]
  {M : Type*} [Category* M] [DaggerCategory M] [MonoidalLeftAction C M] [DaggerAction C M]
  {N : Type*} [Category* N] [Preadditive N] [Linear ℂ N] [CStarCategory N]
  [MonoidalLeftAction C N] [DaggerAction C N]
  (G : M ⥤ N) [G.LeftLinear C] (d : Ocneanu.AveragingData ℂ C)

/-- The average of the squares of the lineators. -/
def actionMetric (m : M) : G.obj m ⟶ G.obj m :=
  d.actionAvg (fun U => lineatorSquare G U m)

variable (hG : Unitary.PreservesDagger G)
include hG in
theorem actionMetric_natural {m n : M} (g : m ⟶ n) :
    G.map g ≫ actionMetric G d n = actionMetric G d m ≫ G.map g := by
  rw [actionMetric, actionMetric, ← d.actionAvg_comp_left, ← d.actionAvg_comp_right]
  exact congrArg d.actionAvg (funext fun U => lineatorSquare_intertwine G hG U g)

include hG in
/-- Unitary covariance of the new metric is the sliding identity applied
to the square of a lineator. -/
theorem actionMetric_covariant [ActionLinear ℂ C N] (X : C) (m : M) :
    μₗ G X m ≫ actionMetric G d (X ⊙ₗ m) ≫ dagger (μₗ G X m) =
      X ⊴ₗ actionMetric G d m := by
  rw [actionMetric, actionMetric, ← d.actionAvg_comp_right, ← d.actionAvg_comp_left,
    ← d.actionAvg_slide X _ (fun f => lineatorSquare_natural G hG f m)]
  exact congrArg d.actionAvg (funext fun U => lineatorSquare_tensor G hG U X m)

omit [DaggerCategory M] [DaggerAction C M] in
theorem actionMetric_positive (hd : d.IsPositive) (m : M) :
    Positive (actionMetric G d m) :=
  hd.positive_actionAvg _ fun _ => positive_square _

omit [DaggerCategory M] [DaggerAction C M] in
theorem actionMetric_isIso (hd : d.IsPositive) (m : M)
    [FiniteDimensional ℂ (G.obj m ⟶ G.obj m)] : IsIso (actionMetric G d m) := by
  obtain ⟨i⟩ := hd.inhabited
  have : IsIso (dagger (μₗ G (d.S i) m)) :=
    (DaggerCategory.daggerIso (Functor.LeftLinear.μₗIso G (d.S i) m)).isIso_hom
  have : Mono (actionMetric G d m) := hd.mono_actionAvg
    (fun U => lineatorSquare G U m) (fun _ => positive_square _) i (by
      dsimp [lineatorSquare]
      infer_instance)
  exact isIso_of_mono_end ℂ _


include hG in
/-- The square roots of an invariant metric form a natural family of
positive automorphisms. Only the endomorphism spaces of functor values
need to be finite dimensional. -/
theorem exists_actionMetric_frame [ActionLinear ℂ C N]
    [∀ m, FiniteDimensional ℂ (G.obj m ⟶ G.obj m)] :
    ∃ w : ∀ m, G.obj m ≅ G.obj m,
      (∀ m, Positive (w m).hom) ∧
      (∀ {m n : M} (f : m ⟶ n), G.map f ≫ (w n).hom = (w m).hom ≫ G.map f) ∧
      ∀ (X : C) (m : M), μₗ G X m ≫ (w (X ⊙ₗ m)).hom ≫ dagger (w (X ⊙ₗ m)).hom ≫
        dagger (μₗ G X m) = X ⊴ₗ ((w m).hom ≫ dagger (w m).hom) := by
  obtain ⟨a, ha⟩ := Ocneanu.exists_positive_averagingData C
  let p := actionMetric_positive G a ha
  have hi : ∀ m, IsIso (actionMetric G a m) := fun m => actionMetric_isIso G a ha m
  have hr : ∀ m, IsIso (root (p m)) := fun m => root_iso (p m)
  let w (m : M) := asIso (root (p m))
  refine ⟨w, fun m => root_positive (p m), fun {m n} f =>
    (root_natural (p m) (p n) (G.map f) (actionMetric_natural G a hG f).symm).symm, ?_⟩
  have e : ∀ m, (w m).hom ≫ dagger (w m).hom = actionMetric G a m := by
    intro m
    change root (p m) ≫ dagger (root (p m)) = _
    rw [(root_positive _).adjoint, root_square]
  intro X m
  rw [reassoc_of% (e (X ⊙ₗ m)), e m]
  exact actionMetric_covariant G a hG X m


include hG in
/-- A positive natural automorphism unitarizes every lineator simultaneously.
No semisimplicity of the module categories or fullness of the functor enters. -/
theorem unitary_lineators_of_dagger [ActionLinear ℂ C N]
    [∀ m, FiniteDimensional ℂ (G.obj m ⟶ G.obj m)] :
    ∃ b : G ≅ G, (∀ m, Positive (b.hom.app m)) ∧
      ∀ (X : C) (m : M), IsUnitaryIso
        ((actionLeft N X).mapIso (b.app m).symm ≪≫
          Functor.LeftLinear.μₗIso G X m ≪≫ b.app (X ⊙ₗ m)) := by
  obtain ⟨w, hw, hn, cov⟩ := exists_actionMetric_frame (C := C) G hG
  let b := NatIso.ofComponents w (fun f => hn f)
  refine ⟨b, hw, fun X m => ?_⟩
  let e := (actionLeft N X).mapIso (b.app m).symm ≪≫
    Functor.LeftLinear.μₗIso G X m ≪≫ b.app (X ⊙ₗ m)
  change dagger e.hom = e.inv
  apply (cancel_epi e.hom).mp
  rw [e.hom_inv_id]
  change (X ⊴ₗ (w m).inv ≫ μₗ G X m ≫ (w (X ⊙ₗ m)).hom) ≫
      dagger (X ⊴ₗ (w m).inv ≫ μₗ G X m ≫ (w (X ⊙ₗ m)).hom) = 𝟙 (X ⊙ₗ G.obj m)
  rw [dagger_comp, dagger_comp, DaggerAction.acted]
  simp only [Category.assoc]
  rw [reassoc_of% (cov X m), ← actionHomRight_comp, ← actionHomRight_comp,
    Category.assoc, dagger_hom_comp_dagger_inv, Category.comp_id, Iso.inv_hom_id,
    actionHomRight_id]

end CatLib.TensorCategory
