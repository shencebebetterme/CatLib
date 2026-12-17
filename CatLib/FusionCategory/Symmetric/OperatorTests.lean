/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:39:35 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OperatorExterior
public import CatLib.CategoryTheory.Monoidal.OperatorPairingTests
public import CatLib.FusionCategory.Symmetric.ExteriorPower

/-! # Finite contraction tests for a positive symmetry

Each elimination step multiplies by an actual scalar operator. Thus it
stays inside the operator system, even when the character takes values
in a larger field. Vanishing of exterior powers bounds the number of
pivots for a simple parameter.
-/

@[expose] public section
noncomputable section
namespace CatLib.OperatorSystem.CharacterOver

open CategoryTheory MonoidalCategory OperatorFamily FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C]
  {W : ℕ → C} {S : OperatorSystem k W} (χ : S.CharacterOver K)
  {X Y : C}

local notation "U" => 𝟙_ C

/-- Close the two parameter slots and evaluate the resulting scalar. -/
def pair (a : OperatorFamily W X) (b : OperatorFamily W Y) (t : (U) ⟶ X ⊗ Y) :=
  χ.eval ((a.product b).pre t)

/-- A single cup suffices to test the X-parameter. -/
def cup (X : C) (a : S.space X) (b : S.space (Xᘁ : C)) :=
  χ.pair a.val b.val (η_ X (Xᘁ))

theorem pair_scale (a : OperatorFamily W X) (ha : a ∈ S.space X)
    {r : OperatorFamily W (U)} (hr : r ∈ S.space _) (b : OperatorFamily W Y)
    (hb : b ∈ S.space Y) (t : (U) ⟶ X ⊗ Y) :
    χ.pair (a.scale r) b t = χ.pair a b t * χ.eval r := by
  rw [pair, scale_product a hr hb, scale_pre]
  exact (Character.scalarTest χ).scale (S.pre (S.product ha hb) t) hr

/-- Clear a pivot without forming any linear combination over K. -/
theorem eliminate (a x : S.space X) (b : S.space (Xᘁ : C)) :
    ∃ z, ∀ y, χ.cup X z y =
      χ.cup X a b * χ.cup X x y - χ.cup X x b * χ.cup X a y := by
  let r (v : S.space X) := (v.val.product b.val).pre (η_ X (Xᘁ))
  have hr (v) : r v ∈ S.space (U) := S.pre (S.product v.property b.property) _
  let u (v w : S.space X) : S.space X :=
    ⟨v.val.scale (r w), S.pre (S.product v.property (hr w)) _⟩
  refine ⟨u x a + (-1 : k) • u a x, fun y => ?_⟩
  change χ.pair (x.val.scale (r a) + (-1 : k) • a.val.scale (r x)) y.val _ = _
  have add (c d : OperatorFamily W X) :
      χ.pair (c + (-1 : k) • d) y.val (η_ X (Xᘁ)) =
      χ.pair c y.val (η_ X (Xᘁ)) - χ.pair d y.val (η_ X (Xᘁ)) := by
    rw [pair, add_product, add_pre, smul_product, smul_pre, map_add, map_smul,
      neg_one_smul, sub_eq_add_neg]
    rfl
  rw [add, χ.pair_scale _ x.property (hr a) _ y.property,
    χ.pair_scale _ a.property (hr x) _ y.property, mul_comm, mul_comm _ (χ.eval (r x))]
  rfl

variable [IsAlgClosed k] [CharZero k]

/-- Finite triangular tests for each simple. -/
def tests (pos : ∀ i : SimpleClass C, ∃ d : ℕ, symmetricDimension k i.rep = d)
    (i : SimpleClass C) : PairingTests.Tests (χ.cup i.rep) k (fun _ => True) := by
  apply Classical.choice
  obtain ⟨d,hd⟩ := pos i
  refine PairingTests.exists_tests _ _ d _ ?_ ?_
  · intro n x y _ lower diag
    by_contra! hlt
    obtain ⟨t,ht⟩ := Character.exists_triangular_test χ (η_ i.rep (i.repᘁ)) n
      (fun j => (x j).val) (fun j => (y j).val) (fun j => (x j).property)
      (fun j => (y j).property) lower
    have hz := antisymmetrizer_eq_zero_of_positive k
      (isZero_of_symmetricDimension_eq_zero k pos) i.rep hd hlt
    have h := congrArg ((n.factorial : k) • ·) hz
    have hn : (n.factorial : k) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [antisymmetrizer, InvolutiveCrossing.projector, smul_inv_smul₀ hn, smul_zero] at h
    rw [h, pre_zero, map_zero] at ht
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => diag j) ht.symm
  · intro a x _ _ b
    obtain ⟨z,e⟩ := χ.eliminate a x b
    exact ⟨z,trivial,e⟩

end CatLib.OperatorSystem.CharacterOver
