module

public import CatLib.Models.GradedVec.Categories
public import CatLib.Models.GradedVec.CenterSupport
public import CatLib.Models.GradedVec.CharacterAutomorphism
public import CatLib.TensorCategory.Center.InvisibleAutomorphism
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! # The infinite dihedral group and EGNO 8.6.3

For the infinite dihedral group, every reflection has infinite conjugacy
class. Hence the sign character fixes every object underlying an object
of the center, even though it negates the homogeneous reflection lines.
The resulting central lift of the unit obstructs factorizability of the
center in characteristic different from two.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.InfiniteDihedral

open CategoryTheory MonoidalCategory DihedralGroup FusionCenter

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable (k : Type) [Field k]

local notation "D" => DihedralGroup 0
local notation "C" => GradedVec k D

/-- The orientation character of the infinite dihedral group. -/
def sign : D →* kˣ where
  toFun
    | r _ => 1
    | sr _ => -1
  map_one' := rfl
  map_mul' := by rintro (i|i) (j|j) <;> simp

/-- The infinitely many homogeneous lines preclude abelian finiteness. -/
theorem not_finite : ¬ FiniteAbelianCategory k C := by
  intro h
  have : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  let : Finite D := Finite.of_equiv _ (simpleClassEquiv k).symm
  have : Finite ℤ := Finite.of_injective (fun i : ℤ => r (n := 0) i) (fun _ _ h => r.inj h)
  exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℤ) this

/-- Conjugating a reflection by the rotations gives infinitely many
distinct reflections. -/
theorem infinite_reflection_class (i : ZMod 0) :
    (Set.range (fun x : D => x⁻¹ * sr i * x)).Infinite := by
  let f : ZMod 0 → D := fun j => sr (i + j + j)
  have inj : Function.Injective f := by
    intro x y e
    have twice : ∀ m x y : ℤ, m + x + x = m + y + y → x = y := by omega
    exact twice i x y (sr.inj e)
  let : Infinite (ZMod 0) := inferInstanceAs (Infinite ℤ)
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨j, rfl⟩
  exact ⟨r j, by simp [f]⟩

/-- The central forgetful functor sees only rotation degrees. -/
theorem sign_fixes_center (Z : Center C) : (characterAut (sign k)).app Z.1 = 𝟙 Z.1 := by
  apply characterMap_of_support
  rintro (i|i) h
  · rfl
  · exact False.elim ((infinite_reflection_class i) (finite_conjugates Z h))

/-- The degree of a reflection distinguishes the sign character from the
trivial tensor automorphism. -/
theorem sign_nontrivial (h : ringChar k ≠ 2) :
    (characterAut (sign k)).app (line k (sr (n := 0) 0)) ≠ 𝟙 _ := by
  apply characterAut_line_ne
  intro he
  exact Ring.neg_one_ne_one_of_char_ne_two h (congrArg Units.val he)

local instance : TensorCategory k C := TensorCategory.ofExisting k _
attribute [local instance] TensorCategory.center

/-- Without a finiteness condition EGNO 8.6.3 fails, even for the
semisimple category of finite-dimensional spaces graded by the infinite
dihedral group. The conclusion holds for every Deligne product model. -/
theorem not_factorizable (h : ringChar k ≠ 2)
    {P : Type 1} [Category.{0} P] [Abelian P] [Linear k P]
    (T : DeligneTensorProduct.{0,1} k (Center C) (Center C) P) :
    ¬ IsFactorizable k (Center C) T :=
  (characterAut (sign k)).not_factorizable_center _ (sign_nontrivial k h)
    (sign_fixes_center k) T

end CatLib.GradedVec.InfiniteDihedral
