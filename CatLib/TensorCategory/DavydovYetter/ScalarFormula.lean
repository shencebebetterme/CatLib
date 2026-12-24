/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:26:07 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.PairBlocks
public import CatLib.TensorCategory.DavydovYetter.ScalarAction
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Order of composition in the action of scalar cochains

For arbitrary tensor functors the half-braiding precedes the scalar
endomorphism. Sliding the scalar to the other side requires an
intertwining identity.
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

section

variable [MonoidalCategory C] [F.Monoidal] [RigidCategory C] [RigidCategory D]
  (B : RelativeCenter F) {P R : D} {m : ℕ}

theorem pairing_injective :
    Function.Injective (fun t : Family F m P R B.1 =>
      post (ε_ (ᘁB.1) B.1) (through (ᘁB) t)) := by
  intro s t h
  funext w
  have hw := congrArg (fun u => u w) h
  simp only [post, through, assoc] at hw
  have e := (cancel_epi (slide (ᘁB) P w).hom).mp hw
  apply (tensorRightHomEquiv _ (ᘁB.1) B.1 (product F m R w)).symm.injective
  have h' := congrArg (· ≫ (ρ_ (product F m R w)).hom) e
  simp only [assoc] at h'
  exact h'

end

variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [RigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F) (A B : RelativeCenter F)

variable (m n : ℕ)
local notation "J" => 𝟙_ (RelativeCenter F)

/-- Component formula for the action defined by (56), including
degree zero in both slots. -/
theorem scalarAction_apply (f : term k (J) (J) n) (g : term k A B m) :
    (scalarAction k p A B m n f g).val = signedConcat g.val (carry B f.val) := by
  apply pairing_injective B
  change post _ (through _ _) = _
  rw [← xi_apply k p A B, xi_scalarAction, cochainProduct_apply, xi_apply]
  exact (pair_signedConcat (ε_ (ᘁB) B) f.val g.val).symm

end CatLib.DavydovYetter.Bar
