/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:25:51 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.ThroughConcat
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The scalar action through a central pairing

The proof takes place on all families of maps. Only the pairing needs
to be a morphism of the relative center.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}
variable {n m : ℕ} {P P' R R' Q B W : D}
  [MonoidalCategory C] [F.Monoidal] {V U : RelativeCenter F} (e : V ⊗ U ⟶ 𝟙_ (RelativeCenter F))

local notation "I" => 𝟙_ D

theorem pair_concat (f : Family F n (I) (I) (I)) (g : Family F m P R V.1) :
    post e.f (through U (concat (carry V f) g)) =
      concat f (post e.f (through U g)) := by
  rw [through_concat, post_concat, carry_pair, concat_post]

theorem pair_reindex {i j : ℕ} (h : i = j) (g : Family F i P R V.1) :
    post e.f (through U (reindex h g)) = reindex h (post e.f (through U g)) := by
  subst j
  rfl

variable [Preadditive D] [MonoidalPreadditive D]

theorem pair_zsmul (z : ℤ) (g : Family F m P R V.1) :
    post e.f (through U (z • g)) = z • post e.f (through U g) := by
  let a := AddMonoidHom.mk' (fun t : Family F m P R V.1 => post e.f (through U t)) (by
    intro s t
    funext w
    simp [post, through, Preadditive.comp_add, Preadditive.add_comp])
  exact map_zsmul a z g

theorem pair_signedConcat (f : Family F n (I) (I) (I)) (g : Family F m P R V.1) :
    post e.f (through U (signedConcat g (carry V f))) =
      signedConcat (post e.f (through U g)) f := by
  rw [signedConcat, signedConcat, pair_zsmul, pair_reindex, pair_concat]

end CatLib.DavydovYetter.Bar
