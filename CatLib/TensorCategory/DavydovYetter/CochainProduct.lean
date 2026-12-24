/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:19:28 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.ProductCycle
public import CatLib.CategoryTheory.Homological.Bar.LinearLift
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The bilinear graded composition of Davydov–Yetter cochains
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

/-- Juxtapose the initial block of length `m` and the final block of length
`n` with the Koszul sign. Both inputs can be arbitrary cochains. -/
def cochainProduct :
    term k A B m →ₗ[k] term k B E n →ₗ[k] term k A E (m+n) :=
  let := comonad_additive p
  letI : (G).toFunctor.Linear k := CatLib.Bar.comonadLinear k p.adjunction
  ((CatLib.Bar.cochainProduct (G) m n k A B E).compl₁₂
    (comparison k p m A B).symm.toLinearMap (comparison k p n B E).symm.toLinearMap).compr₂
    (comparison k p (m+n) A E).toLinearMap

theorem cochainProduct_comparison (g : source p m A ⟶ B) (f : source p n B ⟶ E) :
    cochainProduct k p A B E m n (comparison k p m A B g) (comparison k p n B E f) =
      comparison k p (m+n) A E (CatLib.Bar.liftMap (G) m g n ≫ f) := by
  change comparison k p (m+n) A E (CatLib.Bar.liftMap (G) m
    ((comparison k p m A B).symm _) n ≫ (comparison k p n B E).symm _) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem cochainProduct_apply (g : term k A B m) (f : term k B E n) :
    (cochainProduct k p A B E m n g f).val = signedConcat g.val f.val := by
  obtain ⟨g, rfl⟩ := (comparison k p m A B).surjective g
  obtain ⟨f, rfl⟩ := (comparison k p n B E).surjective f
  rw [cochainProduct_comparison]
  exact product_formula p A B E (m := m) (n := n) g f

theorem cochainProduct_cycle (g : cycles k p A B m) (f : cycles k p B E n) :
    cochainProduct k p A B E m n g.val f.val =
      (productCycle k p A B E m n g f).val := by
  apply Subtype.ext
  rw [cochainProduct_apply, productCycle_apply]

theorem cochainProduct_eq (q : HopfDouble.Relative F) :
    cochainProduct k p A B E m n = cochainProduct k q A B E m n := by
  ext g f : 2
  apply Subtype.ext
  rw [cochainProduct_apply, cochainProduct_apply]

end CatLib.DavydovYetter.Bar
