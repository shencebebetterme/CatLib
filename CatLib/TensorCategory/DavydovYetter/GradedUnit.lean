/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:20:32 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.GradedProduct
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Identity cochains are two-sided units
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
variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [LeftRigidCategory C] [RightRigidCategory D]
  (p : HopfDouble.Relative F) (A B E : RelativeCenter F)

local notation "G" => comonad p
local notation "R" => CatLib.Bar.augmented (Comonad.ε (comonad p))

variable (m n : ℕ)
local notation "H" => fun X Y n => HomologicalComplex.homology (complex k p X Y) n
local notation "J" => 𝟙_ (RelativeCenter F)

/-- The degree-zero cochain given by the identity of a coefficient. -/
def cochainOne : term k A A 0 := comparison k p 0 A A ((G).ε.app A)

theorem cochainOne_apply (w : Word C 0) :
    (cochainOne k p A).val w = (λ_ A.1).inv := by
  rw [cochainOne, comparison_apply, read_zero, ← assoc]
  change (p.unit _ ≫ p.counit A) ≫ _ = _
  rw [p.unit_counit, id_comp]

theorem cochainOne_closed : cochainOne k p A ∈ cycles k p A A 0 :=
  (mem_cycles_iff k p A A 0 _).mpr ((R A).square 0)

/-- The identity cocycle. -/
def identityCycle : cycles k p A A 0 :=
  ⟨cochainOne k p A, cochainOne_closed k p A⟩

theorem cochainProduct_one (g : term k A B m) :
    cochainProduct k p A B B m 0 g (cochainOne k p B) = g := by
  obtain ⟨g, rfl⟩ := (comparison k p m A B).surjective g
  unfold cochainOne
  erw [cochainProduct_comparison k p A B B m 0, CatLib.Bar.liftMap_start]
  rfl

theorem one_cochainProduct (f : term k A B n) :
    regradeTerm k A B (Nat.zero_add n)
      (cochainProduct k p A A B 0 n (cochainOne k p A) f) = f := by
  obtain ⟨f, rfl⟩ := (comparison k p n A B).surjective f
  unfold cochainOne
  erw [cochainProduct_comparison k p A A B 0 n]
  apply regradeTerm_eq
  rw [CatLib.Bar.liftMap_counit]

end CatLib.DavydovYetter.Bar
