/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:23:37 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.GradedYoneda
public import CatLib.TensorCategory.DavydovYetter.ScalarAction
public import CatLib.TensorCategory.DavydovYetter.XiClass
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The graded module on cohomology in FGS Proposition 4.15
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}
variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Abelian D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [RigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F) (A B : RelativeCenter F)

variable (m n : ℕ)
local notation "H" => fun X Y n => HomologicalComplex.homology (complex k p X Y) n
local notation "J" => 𝟙_ (RelativeCenter F)

def scalarCycle (f : cycles k p (J) (J) n) (g : cycles k p A B m) :
    cycles k p A B (m+n) :=
  (xiCycles k p A B (m+n)).symm
    (productCycle k p (A ⊗ ᘁB) (J) (J) m n (xiCycles k p A B m g) f)

theorem scalarCycle_val (f : cycles k p (J) (J) n) (g : cycles k p A B m) :
    (scalarCycle k p A B m n f g).val = scalarAction k p A B m n f.val g.val := by
  apply (xi k p A B (m+n)).injective
  rw [xi_scalarAction]
  have h := congrArg Subtype.val ((xiCycles k p A B (m+n)).apply_symm_apply
    (productCycle k p (A ⊗ ᘁB) (J) (J) m n (xiCycles k p A B m g) f))
  rw [← cochainProduct_cycle] at h
  exact h

/-- The cohomology action given by composition and relative Ext duality. -/
def scalarClass :
    H (J) (J) n →ₗ[k] H A B m →ₗ[k] H A B (m+n) :=
  ((yoneda k p (A ⊗ ᘁB) (J) (J) m n).flip.compl₁₂ LinearMap.id
    (toUnit k p A B m).toLinearMap).compr₂ (toUnit k p A B (m+n)).symm.toLinearMap

theorem toUnit_scalarClass (f : H (J) (J) n) (g : H A B m) :
    toUnit k p A B (m+n) (scalarClass k p A B m n f g) =
      yoneda k p (A ⊗ ᘁB) (J) (J) m n (toUnit k p A B m g) f :=
  (toUnit k p A B (m+n)).apply_symm_apply _

/-- The cochain action descends to cohomology. -/
theorem scalarClass_classOf (f : cycles k p (J) (J) n) (g : cycles k p A B m) :
    scalarClass k p A B m n (classOf k p (J) (J) n f) (classOf k p A B m g) =
      classOf k p A B (m+n) (scalarCycle k p A B m n f g) := by
  apply (toUnit k p A B (m+n)).injective
  rw [toUnit_scalarClass, toUnit_classOf, toUnit_classOf, yoneda_classOf, scalarCycle,
    LinearEquiv.apply_symm_apply]

theorem scalarClass_one (g : H A B m) :
    scalarClass k p A B m 0 (identityClass k p (J)) g = g := by
  obtain ⟨x, rfl⟩ := classOf_surjective k p A B m g
  rw [identityClass, scalarClass_classOf]
  apply congrArg (classOf k p A B m)
  apply Subtype.ext
  rw [scalarCycle_val]
  exact scalarAction_one k p A B m x.val

theorem toUnit_regrade {i j : ℕ} (e : i = j) (g : H A B i) :
    toUnit k p A B j (regradeClass k p A B e g) =
      regradeClass k p (A ⊗ ᘁB) (J) e (toUnit k p A B i g) := by
  subst j
  rfl

theorem scalarClass_assoc {i : ℕ} (g : H A B m) (f : H (J) (J) n) (t : H (J) (J) i) :
    regradeClass k p A B (Nat.add_assoc m n i)
      (scalarClass k p A B (m+n) i t (scalarClass k p A B m n f g)) =
    scalarClass k p A B m (n+i) (yoneda k p (J) (J) (J) n i f t) g := by
  apply (toUnit k p A B (m+(n+i))).injective
  rw [toUnit_regrade, toUnit_scalarClass, toUnit_scalarClass, toUnit_scalarClass, yoneda_assoc]

end CatLib.DavydovYetter.Bar
