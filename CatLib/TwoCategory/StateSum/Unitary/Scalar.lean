/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:04:35 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Unitary.Norm
public import CatLib.TwoCategory.Gray.Monoid
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A many-object C*-bicategory of scalar labels

There is one object for each label. A 1-cell identifies equal labels.
The 2-cell space between parallel 1-cells is the entire complex line.
Both pastings multiply complex numbers. The unitary part of these lines
will recover the circle-valued pointed skeleton.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory
open scoped Bicategory

namespace Unitary
set_option backward.isDefEq.respectTransparency false

/-- The object of degree `degree`. No multiplication on labels is needed yet. -/
@[ext] structure Line (G : Type*) where
  degree : G

namespace Line
variable {G : Type*}

/-- A path between two labels exists precisely when their degrees agree. -/
structure Path (X Y : Line G) : Type where
  eq : X.degree = Y.degree

instance (X Y : Line G) : Subsingleton (Path X Y) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

instance : Quiver (Line G) where Hom := Path
instance pathCategory (X Y : Line G) : Category.{0} (Path X Y) where
  Hom _ _ := ℂ
  id _ := 1
  comp z w := z * w
  id_comp := one_mul
  comp_id := mul_one
  assoc := mul_assoc

variable {X Y Z : Line G} {f g : X ⟶ Y}

/-- The scalar of a 2-cell. -/
def read {f g : Path X Y} (u : f ⟶ g) : ℂ := u

/-- The scalar unit defines a canonical isomorphism of parallel 1-cells. -/
def unit {f g : Path X Y} : f ≅ g where
  hom := (1 : ℂ)
  inv := (1 : ℂ)
  hom_inv_id := one_mul (1 : ℂ)
  inv_hom_id := one_mul (1 : ℂ)

instance : Bicategory.{0,0} (Line G) where
  id _ := ⟨rfl⟩
  comp f g := ⟨f.eq.trans g.eq⟩
  homCategory := pathCategory
  whiskerLeft _ _ _ u := u
  whiskerRight u _ := u
  associator _ _ _ := unit
  leftUnitor _ := unit
  rightUnitor _ := unit
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft u := by change read u = 1 * (read u * 1); simp
  comp_whiskerLeft _ _ _ _ u := by change read u = 1 * (read u * 1); simp
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id u := by change read u = 1 * (read u * 1); simp
  whiskerRight_comp u _ _ := by change read u = 1 * (read u * 1); simp
  whisker_assoc _ _ _ u _ := by change read u = 1 * (read u * 1); simp
  whisker_exchange u v := mul_comm (read v) (read u)
  pentagon _ _ _ _ := by change (1 : ℂ) * (1 * 1) = 1 * 1; simp
  triangle _ _ := one_mul (1 : ℂ)

instance : Bicategory.Strict (Line G) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := Iso.ext rfl
  rightUnitor_eqToIso _ := Iso.ext rfl
  associator_eqToIso _ _ _ := Iso.ext rfl

instance preadditive (X Y : Line G) : Preadditive (X ⟶ Y) where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℂ)
  add_comp _ _ _ a b c := add_mul (read a) (read b) (read c)
  comp_add _ _ _ a b c := mul_add (read a) (read b) (read c)

instance linear (X Y : Line G) : Linear ℂ (X ⟶ Y) where
  homModule _ _ := inferInstanceAs (Module ℂ ℂ)
  smul_comp _ _ _ z a b := mul_assoc z (read a) (read b)
  comp_smul _ _ _ a z b := mul_left_comm (read a) z (read b)

instance locallyLinear : LocallyLinear ℂ (Line G) where
  whiskerLeft_add _ _ _ _ _ := rfl
  add_whiskerRight _ _ _ := rfl
  whiskerLeft_smul _ _ _ _ _ := rfl
  smul_whiskerRight _ _ _ := rfl

instance daggerLine (X Y : Line G) : DaggerCategory (X ⟶ Y) where
  dagger a := @Star.star ℂ _ (read a)
  dagger_id _ := star_one ℂ
  dagger_comp u v := star_mul (read u) (read v)
  dagger_dagger u := star_star (read u)

instance cstar (X Y : Line G) : CStarCategory (X ⟶ Y) where
  toDaggerCategory := daggerLine X Y
  dagger_add u v := star_add (read u) (read v)
  dagger_smul z u := by
    change star (z * read u) = star z * star (read u)
    rw [star_mul,mul_comm]
  homNorm _ _ := inferInstanceAs (Norm ℂ)
  normCore _ _ := (show NormedSpace.Core ℂ ℂ from
    ⟨⟨norm_nonneg,norm_smul,norm_add_le⟩,fun _ => norm_eq_zero⟩)
  complete f g := by
    let core : NormedSpace.Core ℂ ℂ :=
      ⟨⟨norm_nonneg,norm_smul,norm_add_le⟩,fun _ => norm_eq_zero⟩
    let := NormedAddCommGroup.ofCore core
    let := NormedSpace.ofCore core
    exact FiniteDimensional.complete ℂ ℂ
  norm_comp_le u v := (norm_mul (read u) (read v)).le
  norm_comp_dagger u := by
    change ‖read u * star (read u)‖ = ‖read u‖ ^ 2
    rw [norm_mul,norm_star,pow_two]
  comp_dagger_positive u := ⟨read u,rfl⟩

instance daggerBicategory : DaggerBicategory (Line G) where
  left _ _ _ _ := rfl
  right _ _ := rfl
  assoc _ _ _ := star_one ℂ
  unitLeft _ := star_one ℂ
  unitRight _ := star_one ℂ

instance cstarBicategory : CStarBicategory (Line G) where

instance pathDagger (X Y : Line G) : DaggerCategory (Path X Y) := daggerLine X Y

/-- The double of a scalar state evaluates to its nonnegative squared norm. -/
theorem double (u : f ⟶ g) : read (u ≫ dagger u) = (‖read u‖ ^ 2 : ℝ) := by
  change read u * star (read u) = _
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end Line
end Unitary
end CatLib.TwoCategory
