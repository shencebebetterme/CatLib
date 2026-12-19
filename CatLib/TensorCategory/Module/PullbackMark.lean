/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:07:10 +08:00
-/
module

public import CatLib.TensorCategory.Module.MarkedPullback

/-! # Markings are unchanged by pullback of endofunctors -/

@[expose] public section
noncomputable section
namespace CatLib.IdentityLineator
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open RestrictAction
variable {B D N : Type*} [Category* B] [Category* D] [Category* N]
    [MonoidalCategory B] [MonoidalCategory D] [RightRigidCategory B]
    [s : MonoidalLeftAction B N] [MonoidalLeftAction D N]
    (H : B ⥤ D) [H.Monoidal]
    (z : @Functor.LeftLinear N N _ _ (𝟭 N) B _ _ s (action H N))
    (k : Type*) [Field k] [Abelian N] [Linear k N]

set_option quotPrecheck false
local notation "U" => iso s (action H N) z
local notation "d₀" => (show Comparison s from ⟨action H N,z⟩)


open Functor.OplaxMonoidal
variable {A E M : Type*} [Category* A] [Category* E] [Category* M]
    [MonoidalCategory A] [MonoidalCategory E] [MonoidalLeftAction A M]
    (F : E ⥤ DualModuleCategory D N k) [F.Monoidal] (i : A ⥤ E) [i.Monoidal]
    (J : M ⥤ N)
    (x : letI := action F N; letI := action i N; J.LeftLinear A)
local notation "G" => F ⋙ pull H z k
local notation "T" => (letI := action F N; action i N)
local notation "V" => (letI := action (G) N; action i N)
local notation "c₀" => (letI := action F N; letI := action i N; letI := x; μₗ (C := A) J)

theorem pull_assoc (X Y : A) (n : N) :
    (letI := action (G) N; letI := action i N; (αₗ X Y n).hom) =
      (letI := action F N; letI := action i N; (αₗ X Y n).hom) := by
  let f := (F.map (δ i X Y)).unmop.hom.hom.app n
  let g := (δ F (i.obj X) (i.obj Y)).unmop.hom.hom.app n
  change f ≫ (g ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = f ≫ g ≫ 𝟙 _
  simp

theorem pull_unit (n : N) :
    (letI := action (G) N; letI := action i N; (λₗ[A] n).hom) =
      (letI := action F N; letI := action i N; (λₗ[A] n).hom) := by
  let f := (F.map (η i)).unmop.hom.hom.app n
  let g := (η F).unmop.hom.hom.app n
  change f ≫ (g ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = f ≫ g ≫ 𝟙 _
  simp

include x in
/-- Pullback of the endofunctors keeps the same marking on the slice. -/
theorem pull_mark :
    ∃ y : @Functor.LeftLinear M N _ _ J A _ _ _ (V), ∀ X m,
      (@μₗIso M N _ _ J A _ _ _ (V) y X m).hom = c₀ X m := by
  let := action (G) N
  let := action i N
  let : J.LaxLeftLinear A := {
    μₗ := c₀
    μₗ_naturality_left {_ _} f m := by
      let := action F N
      let := action i N
      let := x
      exact μₗ_naturality_left J f m
    μₗ_naturality_right X {_ _} f := by
      let := action F N
      let := action i N
      let := x
      exact μₗ_naturality_right J X f
    μₗ_associativity X Y m := by
      erw [pull_assoc H z k F i X Y (J.obj m)]
      let := action F N
      let := action i N
      let := x
      exact μₗ_associativity J X Y m
    μₗ_unitality m := by
      erw [pull_unit H z k F i (J.obj m)]
      let := action F N
      let := action i N
      let := x
      exact μₗ_unitality J m }
  let (X : A) (m : M) : IsIso (μₗ J X m) :=
    (@μₗIso M N _ _ J A _ _ _ (T) x X m).isIso_hom
  exact ⟨ModuleInternalHom.leftLinearOfIsIso J,fun _ _ => rfl⟩

end CatLib.IdentityLineator
