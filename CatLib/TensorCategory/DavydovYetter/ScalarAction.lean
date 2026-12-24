/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:21:26 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.GradedUnit
public import CatLib.TensorCategory.DavydovYetter.Xi
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The action of trivial-coefficient cochains

This is FGS (56). Products use the order of the blocks of inputs, so the
outer operator occupies the last block.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}
variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [RigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F) (A B : RelativeCenter F)

variable (m n : ℕ)
local notation "J" => 𝟙_ (RelativeCenter F)

/-- The action of a scalar cochain of degree `n` on a cochain of degree `m`. -/
def scalarAction :
    term k (J) (J) n →ₗ[k] term k A B m →ₗ[k] term k A B (m+n) :=
  (((cochainProduct k p (A ⊗ ᘁB) (J) (J) m n).flip.compl₁₂
    LinearMap.id (xi k p A B m).toLinearMap).compr₂ (xi k p A B (m+n)).symm.toLinearMap)

theorem xi_scalarAction (f : term k (J) (J) n) (g : term k A B m) :
    xi k p A B (m+n) (scalarAction k p A B m n f g) =
      cochainProduct k p (A ⊗ ᘁB) (J) (J) m n (xi k p A B m g) f :=
  (xi k p A B (m+n)).apply_symm_apply _

theorem xi_regrade {i j : ℕ} (e : i = j) (g : term k A B i) :
    xi k p A B j (regradeTerm k A B e g) =
      regradeTerm k (A ⊗ ᘁB) (J) e (xi k p A B i g) := by
  subst j
  rfl

theorem scalarAction_one (g : term k A B m) :
    scalarAction k p A B m 0 (cochainOne k p (J)) g = g := by
  apply (xi k p A B m).injective
  erw [xi_scalarAction k p A B m 0, cochainProduct_one]

theorem scalarAction_assoc {i : ℕ}
    (g : term k A B m) (f : term k (J) (J) n) (t : term k (J) (J) i) :
    regradeTerm k A B (Nat.add_assoc m n i)
      (scalarAction k p A B (m+n) i t (scalarAction k p A B m n f g)) =
    scalarAction k p A B m (n+i) (cochainProduct k p (J) (J) (J) n i f t) g := by
  apply (xi k p A B (m+(n+i))).injective
  rw [xi_regrade, xi_scalarAction, xi_scalarAction, xi_scalarAction, cochainProduct_assoc]

theorem scalarAction_d (f : term k (J) (J) n) (g : term k A B m) :
    d k p A B (m+n) (scalarAction k p A B m n f g) =
      (-1 : ℤ)^n • regradeTerm k A B (Nat.succ_add m n)
        (scalarAction k p A B (m+1) n f (d k p A B m g)) +
      scalarAction k p A B m (n+1) (d k p (J) (J) n f) g := by
  apply (xi k p A B (m+n+1)).injective
  rw [← xi_d, xi_scalarAction, cochainProduct_d, map_add, map_zsmul]
  apply congrArg₂ (· + ·)
  · apply congrArg ((-1 : ℤ)^n • ·)
    rw [xi_d]
    have e := xi_regrade k p A B (Nat.succ_add m n)
      (scalarAction k p A B (m+1) n f (d k p A B m g))
    rw [xi_scalarAction] at e
    exact e.symm
  · exact (xi_scalarAction k p A B m (n+1) _ g).symm

end CatLib.DavydovYetter.Bar
