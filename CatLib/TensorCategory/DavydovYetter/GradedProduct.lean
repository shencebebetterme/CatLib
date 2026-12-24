/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:19:53 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.CochainProduct
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Associativity and Leibniz on all Davydov–Yetter cochains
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

variable {i j : ℕ}

/-- The canonical identification for equal degrees. -/
def regradeTerm (e : i = j) : term k A B i ≃ₗ[k] term k A B j := by
  subst j
  exact LinearEquiv.refl _ _

theorem regradeTerm_comparison (e : i = j) (f : source p i A ⟶ B) :
    regradeTerm k A B e (comparison k p i A B f) =
      comparison k p j A B (CatLib.Bar.reindex (G) A e.symm ≫ f) := by
  subst j
  change comparison k p i A B f = comparison k p i A B (𝟙 _ ≫ f)
  rw [id_comp]

theorem regradeTerm_eq (e : i = j) (f : source p i A ⟶ B) (g : source p j A ⟶ B)
    (h : f = CatLib.Bar.reindex (G) A e ≫ g) :
    regradeTerm k A B e (comparison k p i A B f) = comparison k p j A B g := by
  subst j
  exact congrArg (comparison k p i A B) (h.trans (id_comp _))

/-- Associativity with no hypothesis on either differential. -/
theorem cochainProduct_assoc (V : RelativeCenter F)
    (g : term k A B m) (f : term k B E n) (t : term k E V i) :
    regradeTerm k A V (Nat.add_assoc m n i)
      (cochainProduct k p A E V (m+n) i (cochainProduct k p A B E m n g f) t) =
    cochainProduct k p A B V m (n+i) g (cochainProduct k p B E V n i f t) := by
  let := comonad_additive p
  obtain ⟨g, rfl⟩ := (comparison k p m A B).surjective g
  obtain ⟨f, rfl⟩ := (comparison k p n B E).surjective f
  obtain ⟨t, rfl⟩ := (comparison k p i E V).surjective t
  erw [cochainProduct_comparison k p A B E m n, cochainProduct_comparison k p A E V (m+n) i,
    cochainProduct_comparison k p B E V n i, cochainProduct_comparison k p A B V m (n+i)]
  apply regradeTerm_eq
  rw [CatLib.Bar.liftMap_comp, assoc, assoc]

/-- The sign is the degree of the last block, since the composition is
`f` after `g`. -/
theorem cochainProduct_d (g : term k A B m) (f : term k B E n) :
    d k p A E (m+n) (cochainProduct k p A B E m n g f) =
      (-1 : ℤ)^n • regradeTerm k A E (Nat.succ_add m n)
        (cochainProduct k p A B E (m+1) n (d k p A B m g) f) +
      cochainProduct k p A B E m (n+1) g (d k p B E n f) := by
  let := comonad_additive p
  obtain ⟨g, rfl⟩ := (comparison k p m A B).surjective g
  obtain ⟨f, rfl⟩ := (comparison k p n B E).surjective f
  erw [cochainProduct_comparison k p A B E m n, d_comparison, d_comparison, d_comparison,
    cochainProduct_comparison k p A B E (m+1) n, cochainProduct_comparison k p A B E m (n+1),
    regradeTerm_comparison]
  rw [← assoc, CatLib.Bar.liftMap_d, Preadditive.add_comp, Preadditive.zsmul_comp,
    assoc, assoc, map_add, map_zsmul]
  rfl

end CatLib.DavydovYetter.Bar
