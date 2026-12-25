/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:39:00 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Linearize

/-! # A cosimplicial group with two marked simplices

Label maps to a fixed ordinal by elements of a group. A generator may
occur only where the map contains its marked simplex. If the two marks
cannot occur across linked images, the resulting algebra satisfies the
required commutation bound.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

namespace Marked
variable {S T I J K : SimplexCategory} {G : Type*} [Group G] {n : ℕ}

/-- A map contains the mark if the mark factors through it. -/
def Contains (x : S ⟶ T) (z : I ⟶ T) : Prop := ∃ f, f ≫ z = x

lemma Contains.weaken {x : S ⟶ T} {z : J ⟶ T} {f : I ⟶ J}
    (e : Contains x (f ≫ z)) : Contains x z := by
  obtain ⟨g,h⟩ := e
  exact ⟨g ≫ f, by rwa [Category.assoc]⟩

/-- The marks cannot factor through two linked images and a common postcomposition. -/
def Apart (n : ℕ) (x y : S ⟶ T) : Prop :=
  ∀ {J : SimplexCategory} (a b : S ⟶ J) (z : J ⟶ T),
    a ≫ z = x → b ≫ z = y → ¬Linked (cutoff n) a b

variable (x y : S ⟶ T) (p q : G)

/-- When only one mark occurs, allow only its cyclic subgroup. -/
def labels (I : SimplexCategory) : Subgroup ((I ⟶ T) → G) where
  carrier := {a | ∀ z, (¬Contains x z → a z ∈ Subgroup.zpowers q) ∧
    (¬Contains y z → a z ∈ Subgroup.zpowers p) ∧ (¬Contains x z → ¬Contains y z → a z = 1)}
  one_mem' z := ⟨fun _ => Subgroup.one_mem _, fun _ => Subgroup.one_mem _, fun _ _ => rfl⟩
  mul_mem' {a b} ha hb z := ⟨fun e => Subgroup.mul_mem _ ((ha z).1 e) ((hb z).1 e),
    fun e => Subgroup.mul_mem _ ((ha z).2.1 e) ((hb z).2.1 e),
    fun e d => by rw [Pi.mul_apply, (ha z).2.2 e d, (hb z).2.2 e d, one_mul]⟩
  inv_mem' {a} ha z := ⟨fun e => Subgroup.inv_mem _ ((ha z).1 e),
    fun e => Subgroup.inv_mem _ ((ha z).2.1 e),
    fun e d => by rw [Pi.inv_apply, (ha z).2.2 e d, inv_one]⟩

def push (f : I ⟶ J) : labels x y p q I →* labels x y p q J where
  toFun a := ⟨fun z => a.val (f ≫ z), fun _ =>
    ⟨fun e => (a.property _).1 (e ∘ Contains.weaken),
      fun e => (a.property _).2.1 (e ∘ Contains.weaken),
      fun e d => (a.property _).2.2 (e ∘ Contains.weaken) (d ∘ Contains.weaken)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The cosimplicial group of permitted labellings. -/
def group : CosimplicialObject GrpCat where
  obj I := GrpCat.of (labels x y p q I)
  map f := GrpCat.ofHom (push x y p q f)
  map_id I := by
    ext a z
    exact congrArg a.val (Category.id_comp z)
  map_comp f g := by
    ext a z
    exact congrArg a.val (Category.assoc _ _ z)

variable {x y}

lemma common_powers {u v w : G} (e : u ∈ Subgroup.zpowers w) (d : v ∈ Subgroup.zpowers w) :
    Commute u v := by
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp e
  obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp d
  exact ((Commute.refl w).zpow_left i).zpow_right j

theorem Apart.exclude (h : Apart n x y) {f g : I ⟶ J}
    (e : Linked (cutoff n) f g) (z : J ⟶ T) :
    Contains x (f ≫ z) → ¬Contains y (g ≫ z) := by
  rintro ⟨a,rfl⟩ ⟨b,rfl⟩
  exact h (a ≫ f) (b ≫ g) z (Category.assoc ..) (Category.assoc ..) (e.precomp a b)

theorem commutative (h : Apart n x y) : GroupCommutativeTo n (group x y p q) := by
  intro I J f g e a b
  apply Subtype.ext
  funext z
  change Commute (a.val (f ≫ z)) (b.val (g ≫ z))
  by_cases ax : Contains x (f ≫ z)
  · have by' := Apart.exclude h e z ax
    by_cases ay : Contains y (f ≫ z)
    · have bx := mt (Apart.exclude h e.symm z) (not_not.mpr ay)
      rw [(b.property _).2.2 bx by']
      exact Commute.one_right _
    · exact common_powers ((a.property _).2.1 ay) ((b.property _).2.1 by')
  · by_cases ay : Contains y (f ≫ z)
    · have bx := mt (Apart.exclude h e.symm z) (not_not.mpr ay)
      exact common_powers ((a.property _).1 ax) ((b.property _).1 bx)
    · rw [(a.property _).2.2 ax ay]
      exact Commute.one_left _

end Marked

end CatLib.Cosimplicial
