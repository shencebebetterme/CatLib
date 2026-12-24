/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:33:10 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.ReadProduct
public import CatLib.TensorCategory.DavydovYetter.Differential
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Signed block formula for the Yoneda product

The only change of index is commutativity of natural-number
addition, since words are peeled from the left but the resolution
is indexed by the number of variables already encountered.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D}

variable {n m : ℕ} {P R W P' R' Q V : D}

/-- Change the length index of a family by an equality. -/
def reindex (h : n = m) (t : Family F n P R Q) : Family F m P R Q :=
  h ▸ t

variable [Preadditive D]

/-- Apply the first cochain on the initial `m` letters, then the second
cochain on the last `n` letters, with the sign of Theorem 4.12. -/
def signedConcat (g : Family F m P R Q) (f : Family F n Q (𝟙_ D) V) :
    Family F (m+n) P R V :=
  (-1 : ℤ)^(n*m) • reindex (Nat.add_comm n m) (concat f g)


variable [MonoidalCategory C] [F.Monoidal] [LeftRigidCategory C] [RightRigidCategory D]
  (p : HopfDouble.Relative F)


variable [MonoidalPreadditive D]
local notation "G" => comonad p
local notation "R₀" => CatLib.Bar.augmented (Comonad.ε (comonad p))

variable (A B E : RelativeCenter F)

theorem read_reindex (h : m = n) (f : source p n A ⟶ B) :
    read p m A B (((R₀) A).castTerm h ≫ f) = reindex h.symm (read p n A B f) := by
  subst n
  change read p m A B (𝟙 _ ≫ f) = read p m A B f
  rw [id_comp]

theorem read_zsmul (z : ℤ) (f : source p n A ⟶ B) :
    read p n A B (z • f) = z • read p n A B f := by
  let r := AddMonoidHom.mk' (read p n A B) (fun x y => by
    rw [← sub_eq_iff_eq_add, ← read_sub, add_sub_cancel_right])
  exact map_zsmul r z f

/-- Faitg–Gainutdinov–Schweigert Theorem 4.12 at the level of
cochains, for the explicit comparison diagram. -/
theorem product_formula (g : source p m A ⟶ B) (f : source p n B ⟶ E) :
    read p (m+n) A E (CatLib.Bar.liftMap (G) m g n ≫ f) =
      signedConcat (read p m A B g) (read p n B E f) := by
  rw [CatLib.Bar.liftMap, Preadditive.zsmul_comp, read_zsmul, assoc,
    read_reindex, read_extendAt]
  rfl

end CatLib.DavydovYetter.Bar
