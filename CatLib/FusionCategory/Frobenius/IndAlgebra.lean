/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:13:22 +08:00
-/
module

public import CatLib.CategoryTheory.Ind.Linear
public import CatLib.FusionCategory.Frobenius.BraidedCoinvariants
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! # The braid coinvariant algebra as an ind-object

The direct sum of the finite quotients carries the multiplication
induced by concatenation of words. The category need only be braided.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants.IndAlgebra
open CategoryTheory MonoidalCategory Limits IndTensor
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C]
local notation "J" => Ind.yoneda (C := C)

section Joint
variable {I H : Type} {A : I → C} {B : H → C} {U V W : Ind C}

/-- Jointly epic families of finite points. -/
def Joint (x : ∀ i, (J).obj (A i) ⟶ U) : Prop :=
  ∀ {Y : Ind C} (f g : U ⟶ Y), (∀ i, x i ≫ f = x i ≫ g) → f = g

theorem Joint.pairs {x : ∀ i, (J).obj (A i) ⟶ U} {y : ∀ j, (J).obj (B j) ⟶ V}
    (hx : Joint x) (hy : Joint y) (f g : product U V ⟶ W)
    (h : ∀ i j, pair (x i) (y j) ≫ f = pair (x i) (y j) ≫ g) : f = g := by
  let adj := Adjunction.ofIsLeftAdjoint (tensorR V)
  apply (adj.homEquiv U W).injective
  apply hx
  intro i
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
  apply congrArg
  let adj' := Adjunction.ofIsLeftAdjoint (tensorL ((J).obj (A i)))
  apply (adj'.homEquiv V W).injective
  apply hy
  intro j
  rw [← adj'.homEquiv_naturality_left, ← adj'.homEquiv_naturality_left]
  apply congrArg
  have hi := isIso_pair (𝟙 ((J).obj (A i))) (𝟙 ((J).obj (B j)))
  apply (cancel_epi (pair (𝟙 ((J).obj (A i))) (𝟙 ((J).obj (B j))))).mp
  rw [pair_tensorL_assoc, pair_tensorR_assoc, pair_tensorL_assoc, pair_tensorR_assoc, h]

theorem Joint.pairing {x : ∀ i, (J).obj (A i) ⟶ U} {y : ∀ j, (J).obj (B j) ⟶ V}
    (hx : Joint x) (hy : Joint y) :
    Joint (A := fun p : I × H => A p.1 ⊗ B p.2)
      (fun p : I × H => pair (x p.1) (y p.2)) :=
  fun f g h => hx.pairs hy f g (fun i j => h (i,j))

end Joint

variable (X : C)
abbrev stages (i : ℕ) : Ind C := (J).obj (obj X i)
abbrev total : Ind C := ∐ stages X
abbrev incl (i : ℕ) : (J).obj (obj X i) ⟶ total X := Sigma.ι (stages X) i

omit [RigidCategory C] in
theorem joint : Joint (incl X) := fun f g h => Sigma.hom_ext f g h

/-- Extend a family of arrows along the image of a coproduct. -/
def extendSum (G : Ind C ⥤ Ind C) [G.IsLeftAdjoint] {Y : Ind C}
    (u : ∀ i, G.obj (stages X i) ⟶ Y) : G.obj (total X) ⟶ Y :=
  inv (sigmaComparison G (stages X)) ≫ Sigma.desc u

omit [RigidCategory C] in
@[reassoc] theorem incl_extendSum (G : Ind C ⥤ Ind C) [G.IsLeftAdjoint] {Y : Ind C}
    (u : ∀ i, G.obj (stages X i) ⟶ Y) (i : ℕ) :
    G.map (incl X i) ≫ extendSum X G u = u i := by
  rw [extendSum, incl, map_ι_comp_inv_sigmaComparison_assoc, Sigma.ι_comp_desc]

def productMap : product (total X) (total X) ⟶ total X :=
  extendSum X (tensorR (total X)) fun i =>
    extendSum X (tensorL (stages X i)) fun j =>
      (comparison _ _).hom ≫ (J).map (mul X i j) ≫ incl X (i+j)

@[reassoc] theorem pair_productMap (i j : ℕ) :
    pair (incl X i) (incl X j) ≫ productMap X = (J).map (mul X i j) ≫ incl X (i+j) := by
  rw [← pair_tensorR, Category.assoc, productMap, incl_extendSum, ← pair_tensorL,
    Category.assoc, incl_extendSum, pair_comparison_assoc]

def unitMap : unit C ⟶ total X := (J).map (π X 0) ≫ incl X 0

omit [RigidCategory C] in
theorem cast {i j : ℕ} (h : i = j) :
    (J).map (eqToHom (congrArg (obj X) h)) ≫ incl X j = incl X i := by
  subst j
  simp

omit [Abelian C] [RigidCategory C] [BraidedCategory C] in
theorem jointUnit : Joint (A := fun _ : Unit => (𝟙_ C)) (fun _ => 𝟙 (unit C)) := by
  intro Y f g h
  simpa using h ()

theorem left_unit : push (unitMap X) (𝟙 (total X)) ≫ productMap X = leftUnit _ := by
  apply jointUnit.pairs (joint X)
  intro _ i
  rw [pair_push_assoc, Category.id_comp, Category.comp_id, unitMap, ← pair_pre_left_assoc,
    pair_productMap, pair_leftUnit, ← unit_mul X i, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, cast X (Nat.zero_add i)]

theorem right_unit : push (𝟙 (total X)) (unitMap X) ≫ productMap X = rightUnit _ := by
  apply Joint.pairs (joint X) jointUnit
  intro i _
  rw [pair_push_assoc, Category.id_comp, Category.comp_id, unitMap, ← pair_pre_right_assoc,
    pair_productMap, pair_rightUnit, ← mul_unit X i, Functor.map_comp, Category.assoc]
  rfl

theorem associative :
    push (productMap X) (𝟙 (total X)) ≫ productMap X =
      assoc (total X) (total X) (total X) ≫ push (𝟙 (total X)) (productMap X) ≫ productMap X := by
  apply Joint.pairs (Joint.pairing (joint X) (joint X)) (joint X)
  rintro ⟨i,j⟩ k
  dsimp only
  rw [pair_push_assoc, pair_productMap, Category.comp_id, ← pair_pre_left_assoc, pair_productMap,
    pair_assoc_assoc, pair_push_assoc, Category.comp_id, pair_productMap,
    ← pair_pre_right_assoc, pair_productMap, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, ← mul_assoc X i j k]
  conv_rhs =>
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, cast X (Nat.add_assoc i j k)]
  rw [Functor.map_comp, Category.assoc]

theorem commutative : swap (total X) (total X) ≫ productMap X = productMap X := by
  apply Joint.pairs (joint X) (joint X)
  intro i j
  rw [pair_swap_assoc, pair_productMap, pair_productMap, ← Functor.map_comp_assoc,
    braiding_mul, Functor.map_comp, Category.assoc, cast X (Nat.add_comm i j)]

instance : MonObj (total X) where
  one := unitMap X
  mul := productMap X
  one_mul := left_unit X
  mul_one := right_unit X
  mul_assoc := associative X

instance : IsCommMonObj (total X) := ⟨commutative X⟩

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
