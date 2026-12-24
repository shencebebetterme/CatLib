/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:34:48 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.PathClass

/-! # Homogeneous relative cohomology classes

Recording the degree with the class allows the two routes around a
rectangle of extensions to be compared before choosing the equality
of degrees. Only homogeneous elements are needed.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] {m n : ℕ}
  (k : Type*) [CommRing k] [Linear k C] {P : Augmented C} {X Y Z : C}
local notation "Ext" => fun V i => HomologicalComplex.homology (P.complex k V) i

namespace Augmented

/-- A homogeneous cohomology class of arbitrary nonnegative degree. -/
def Homogeneous (P : Augmented C) (Y : C) : Type v :=
  Σ n : ℕ, (P.complex k Y).homology n

namespace Homogeneous

variable (P) (X)

/-- Retain the degree when passing to the disjoint union. -/
def tag (x : Ext X n) : Homogeneous k P X := ⟨n, x⟩

theorem tag_regrade (e : m = n) (x : Ext X m) :
    tag k P X (regrade k P X e x) = tag k P X x := by
  subst n
  rfl

theorem tag_eq (e : m = n) (x : Ext X m) (y : Ext X n) :
    tag k P X x = tag k P X y ↔ regrade k P X e x = y := by
  subst n
  exact ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => congrArg _ h⟩

variable {X}

/-- Apply an integral scalar without changing the degree. -/
def scale (s : ℤ) (x : Homogeneous k P X) : Homogeneous k P X := ⟨x.1, s • x.2⟩

theorem scale_scale (s t : ℤ) (x : Homogeneous k P X) :
    scale k P s (scale k P t x) = scale k P (s*t) x := by
  simp only [scale, smul_smul]

theorem scale_tag (s : ℤ) (x : Ext X n) :
    scale k P s (tag k P X x) = tag k P X (s • x) := rfl

def post (f : X ⟶ Y) (x : Homogeneous k P X) : Homogeneous k P Y :=
  ⟨x.1, P.postClass k f x.1 x.2⟩

theorem post_scale (f : X ⟶ Y) (s : ℤ) (x : Homogeneous k P X) :
    post k P f (scale k P s x) = scale k P s (post k P f x) := by
  exact congrArg (tag k P Y (n := x.1)) (map_zsmul (P.postClass k f x.1) s x.2)

theorem post_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Homogeneous k P X) :
    post k P g (post k P f x) = post k P (f ≫ g) x := by
  simp only [post, postClass_comp, LinearMap.comp_apply]

theorem post_id (x : Homogeneous k P X) : post k P (𝟙 X) x = x := by
  simp only [post, postClass_id, LinearMap.id_apply]
  rfl

end Homogeneous

end Augmented

end CatLib
