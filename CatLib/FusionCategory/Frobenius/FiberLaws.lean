/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:53:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CoinvariantTwist
public import Mathlib.CategoryTheory.Monoidal.Mon
public import CatLib.CategoryTheory.Abelian.SimpleComponents

/-!
# Algebra laws on a fiber of the braid coinvariants

The homogeneous maps to the fiber need only be jointly epic. Rigidity
preserves this property under tensoring in either variable, so the
algebra laws can be checked before taking the fiber. No infinite sum
object in the fusion category is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants.FiberLaws
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Rigidity
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    {I J : Type*} {U : I → C} {V : J → C} {A B Y : C}
    (e : ∀ i, U i ⟶ A)
    (he : ∀ {Z : C} (f g : A ⟶ Z), (∀ i, e i ≫ f = e i ≫ g) → f = g)
include he

theorem ext_right (B : C) (f g : A ⊗ B ⟶ Y)
    (h : ∀ i, e i ▷ B ≫ f = e i ▷ B ≫ g) : f = g := by
  let adj := tensorRightAdjunction B (Bᘁ)
  apply (adj.homEquiv _ _).injective
  apply he
  intro i
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
  exact congrArg _ (h i)

theorem ext_left (B : C) (f g : B ⊗ A ⟶ Y)
    (h : ∀ i, B ◁ e i ≫ f = B ◁ e i ≫ g) : f = g := by
  let adj := tensorLeftAdjunction (ᘁB) B
  apply (adj.homEquiv _ _).injective
  apply he
  intro i
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
  exact congrArg _ (h i)

theorem ext_tensor (d : ∀ j, V j ⟶ B)
    (hd : ∀ {Z : C} (f g : B ⟶ Z), (∀ j, d j ≫ f = d j ≫ g) → f = g)
    (f g : A ⊗ B ⟶ Y) (h : ∀ i j, (e i ⊗ₘ d j) ≫ f = (e i ⊗ₘ d j) ≫ g) : f = g := by
  apply ext_right e he
  intro i
  apply ext_left d hd
  intro j
  rw [← tensorHom_def'_assoc, ← tensorHom_def'_assoc]
  exact h i j

theorem ext_three (f g : (A ⊗ A) ⊗ A ⟶ Y)
    (h : ∀ i j l, ((e i ⊗ₘ e j) ⊗ₘ e l) ≫ f = ((e i ⊗ₘ e j) ⊗ₘ e l) ≫ g) : f = g := by
  apply ext_tensor (U := fun u : I × I ↦ U u.1 ⊗ U u.2) (fun u ↦ e u.1 ⊗ₘ e u.2) _ e he
  · exact fun u l ↦ h u.1 u.2 l
  · exact fun a b hab ↦ ext_tensor e he e he a b (fun i j ↦ hab (i,j))

end Rigidity

section Laws
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Abelian C] [RigidCategory C] {X A : C}
    (e : ∀ n, obj X n ⟶ A)
    (he : ∀ {Y : C} (f g : A ⟶ Y), (∀ n, e n ≫ f = e n ≫ g) → f = g)
    (p : A ⊗ A ⟶ A)
    (hp : ∀ i j, mul X i j ≫ e (i+j) = (e i ⊗ₘ e j) ≫ p)

omit [RigidCategory C] in
theorem cast {n m : ℕ} (h : n = m) : eqToHom (congrArg (obj X) h) ≫ e m = e n := by
  subst m
  simp

include he hp

theorem one_mul : (π X 0 ≫ e 0) ▷ A ≫ p = (λ_ A).hom := by
  apply ext_left e he
  intro i
  rw [← tensorHom_def'_assoc, ← whiskerRight_comp_tensorHom_assoc, ← hp,
    leftUnitor_naturality, ← unit_mul X i, Category.assoc, Category.assoc, cast e (Nat.zero_add i)]

theorem mul_one : A ◁ (π X 0 ≫ e 0) ≫ p = (ρ_ A).hom := by
  apply ext_right e he
  intro i
  rw [← tensorHom_def_assoc, ← whiskerLeft_comp_tensorHom_assoc, ← hp,
    rightUnitor_naturality, ← mul_unit X i, Category.assoc]
  rfl

theorem assoc : p ▷ A ≫ p = (α_ A A A).hom ≫ A ◁ p ≫ p := by
  apply ext_three e he
  intro i j l
  rw [tensorHom_comp_whiskerRight_assoc, ← hp, ← whiskerRight_comp_tensorHom_assoc,
    ← hp, associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, ← hp,
    ← whiskerLeft_comp_tensorHom_assoc, ← hp, ← reassoc_of% (mul_assoc X i j l),
    cast e (Nat.add_assoc i j l)]

theorem braid : (β_ A A).hom ≫ p = p := by
  apply ext_tensor e he e he
  intro i j
  rw [braiding_naturality_assoc, ← hp, ← hp, ← Category.assoc, braiding_mul,
    Category.assoc, cast e (Nat.add_comm i j)]

/-- Multiplication on the fiber, with the unit supplied by degree zero. -/
@[instance_reducible] def monObj
    (he : ∀ {Y : C} (f g : A ⟶ Y), (∀ n, e n ≫ f = e n ≫ g) → f = g)
    (p : A ⊗ A ⟶ A)
    (hp : ∀ i j, mul X i j ≫ e (i+j) = (e i ⊗ₘ e j) ≫ p) : MonObj A where
  one := π X 0 ≫ e 0
  mul := p
  one_mul := one_mul e he p hp
  mul_one := mul_one e he p hp
  mul_assoc := assoc e he p hp

theorem commutative : letI := monObj e he p hp; IsCommMonObj A := by
  let := monObj e he p hp
  exact ⟨braid e he p hp⟩

omit hp in
/-- Trivial twist propagates to the fiber even before a product is given. -/
theorem twist (t : BraidingTwist C) (hX : t.θ.hom.app X = 𝟙 X) :
    t.θ.hom.app A = 𝟙 A := by
  apply he
  intro n
  simpa only [Functor.id_obj, Functor.id_map, twist_obj X t hX, Category.id_comp,
    Category.comp_id] using t.θ.hom.naturality (e n)

end Laws

section Span
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsMultifusionCategory k C]
    [BraidedCategory C] {X A : C} (e : ∀ n, obj X n ⟶ A)

/-- It suffices that homogeneous columns span each simple multiplicity
space. No assumption on the length of the fiber is needed. -/
theorem joint_of_span
    (span : ∀ i : SimpleClass C,
      Submodule.span k {a : i.rep ⟶ A | ∃ n, ∃ b : i.rep ⟶ obj X n, a = b ≫ e n} = ⊤)
    {Y : C} (f g : A ⟶ Y) (h : ∀ n, e n ≫ f = e n ≫ g) : f = g := by
  apply hom_ext_from_simple k
  intro i a
  have ha : a ∈ Submodule.span k
      {a : i.rep ⟶ A | ∃ n, ∃ b : i.rep ⟶ obj X n, a = b ≫ e n} := by rw [span]; trivial
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, b, rfl⟩ := hx
    rw [Category.assoc, h, Category.assoc]
  | zero => simp
  | add x y _ _ hx hy => rw [Preadditive.add_comp, Preadditive.add_comp, hx, hy]
  | smul a x _ hx => rw [Linear.smul_comp, Linear.smul_comp, hx]

end Span
end CatLib.Frobenius.BraidCoinvariants.FiberLaws
