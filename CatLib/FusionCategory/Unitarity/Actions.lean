/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:01:23 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Tensorators
public import CatLib.TensorCategory.Module.LineatorTransport

/-! # Dagger actions and the positive iteration of lineators -/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.Modules
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C M N : Type*} [Category* C] [Category* M] [Category* N]
  [MonoidalCategory C] [DaggerCategory C] [DaggerCategory M] [DaggerCategory N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]

/-- An action by dagger functors with unitary associativity and unit constraints. -/
class DaggerAction (C M : Type*) [Category* C] [Category* M] [MonoidalCategory C]
    [DaggerCategory C] [DaggerCategory M] [MonoidalLeftAction C M] : Prop where
  acting {X Y : C} (f : X ⟶ Y) (m : M) : dagger (f ⊵ₗ m) = dagger f ⊵ₗ m
  acted (X : C) {m n : M} (f : m ⟶ n) : dagger (X ⊴ₗ f) = X ⊴ₗ dagger f
  assoc (X Y : C) (m : M) : IsUnitaryIso (αₗ X Y m)
  unit (m : M) : IsUnitaryIso (λₗ[C] m)

open DaggerAction
variable [DaggerAction C M] [DaggerAction C N]
variable {F : M ⥤ N} [F.Full] [F.Faithful]

/-- Evaluate a specified choice of module structure. -/
abbrev line (K : F.LeftLinear C) (X : C) (m : M) := letI := K
                                                    μₗ F X m

omit [DaggerCategory C] [DaggerCategory M] [DaggerCategory N] [DaggerAction C M]
  [DaggerAction C N] [F.Full] [F.Faithful] in
theorem line_nat (K : F.LeftLinear C) (X : C) {m n : M} (f : m ⟶ n) :
    X ⊴ₗ F.map f ≫ line K X n = line K X m ≫ F.map (X ⊴ₗ f) := by
  let := K
  exact μₗ_naturality_right F X f

private theorem combine (h : PreservesDagger F) (K L : F.LeftLinear C) (X Y : C) (m : M) :
    X ⊴ₗ step (line K Y m) (line L Y m) ≫ step (line K X (Y ⊙ₗ m)) (line L X (Y ⊙ₗ m)) =
      step (X ⊴ₗ line K Y m ≫ line K X (Y ⊙ₗ m)) (X ⊴ₗ line L Y m ≫ line L X (Y ⊙ₗ m)) := by
  let f := line L Y m
  let t := F.preimage (dagger f ≫ f)
  have eq : F.map t = dagger f ≫ f := F.map_preimage _
  have sa : dagger t = t := by
    apply F.map_injective
    rw [h,eq]
    simp
  rw [show X ⊴ₗ step (line K Y m) f = step (X ⊴ₗ line K Y m) (X ⊴ₗ f) by
    simp only [step,actionHomRight_comp,acted]]
  apply stitch (t := F.map (X ⊴ₗ t))
  · simpa only [eq,actionHomRight_comp,acted] using line_nat K X t
  · simpa only [eq,actionHomRight_comp,acted] using line_nat L X t
  · rw [← h,acted,sa]

/-- Change the lineator by the positive square of a second lineator. -/
@[instance_reducible] def advance (h : PreservesDagger F) (K L : F.LeftLinear C) : F.LeftLinear C := by
  have nat (A : F.LeftLinear C) {X Y : C} (f : X ⟶ Y) (m : M) :
      f ⊵ₗ F.obj m ≫ line A Y m = line A X m ≫ F.map (f ⊵ₗ m) := by
    let := A
    exact μₗ_naturality_left F f m
  have ass (A : F.LeftLinear C) (X Y : C) (m : M) :
      line A (X ⊗ Y) m ≫ F.map (αₗ X Y m).hom =
        (αₗ X Y (F.obj m)).hom ≫ X ⊴ₗ line A Y m ≫ line A X (Y ⊙ₗ m) := by
    let := A
    exact μₗ_associativity F X Y m
  have unit' (A : F.LeftLinear C) (m : M) :
      (λₗ[C] (F.obj m)).hom = line A (𝟙_ C) m ≫ F.map (λₗ[C] m).hom := by
    let := A
    exact μₗ_unitality F m
  letI : F.LaxLeftLinear C := {
    μₗ X m := step (line K X m) (line L X m)
    μₗ_naturality_left := by
      intro X Y f m
      refine square (nat K f m) (nat L f m) ?_
      rw [acting,← h,acting,nat]
    μₗ_naturality_right := by
      intro X m n f
      refine square (line_nat K X f) (line_nat L X f) ?_
      rw [acted,← h,← h,acted,line_nat]
    μₗ_associativity := by
      intro X Y m
      rw [combine h, ← Functor.mapIso_hom, step_post _ _ _ (map_unitary h (assoc X Y m)),
        step_pre _ _ _ (assoc X Y _),Functor.mapIso_hom,ass,ass]
    μₗ_unitality := by
      intro m
      rw [← Functor.mapIso_hom, step_post _ _ _ (map_unitary h (unit m)),
        Functor.mapIso_hom,← unit',← unit',step_unit _ (unit _)] }
  letI (X : C) (m : M) : IsIso (μₗ F X m) :=
    (stepIso (letI := K; Functor.LeftLinear.μₗIso F X m)
      (letI := L; Functor.LeftLinear.μₗIso F X m)).isIso_hom
  exact ModuleInternalHom.leftLinearOfIsIso F

end CatLib.Unitary.Modules
