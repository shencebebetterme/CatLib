/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:07:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteBimodule
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Outer generators of a free bimodule

Finite points factor through a pair of columns with one fixed middle
object. Multiplication on either outer slot acts on the corresponding
column, and a finite list of simple columns generates all columns.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants.IndAlgebra
open CategoryTheory MonoidalCategory Limits Hochschild
open scoped IndTensor TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C] (X : C)
local notation "B" => total X
local notation "Reg" => Bimod.regular (Mon.mk (total X))
local notation "R" => InvariantAlgebra X
local notation "J" => Ind.yoneda (C := C)

/-- Induction on any column from generators on simple objects. -/
theorem column_induction {n : SimpleClass C → ℕ}
    (s : ∀ i : SimpleClass C, Fin (n i) → ColumnModule X i.rep)
    (hs : ∀ i, Submodule.span R (Set.range (s i)) = ⊤)
    (P : ∀ A : C, ((J).obj A ⟶ B) → Prop)
    (zero : ∀ A, P A 0)
    (add : ∀ A x y, P A x → P A y → P A (x + y))
    (pre : ∀ A A' (a : A' ⟶ A) x, P A x → P A' ((J).map a ≫ x))
    (scalar : ∀ A r x, P A x → P A (x ≫ Invariant.left B Reg (scalarPoint X r)))
    (gen : ∀ i j, P i.rep (columnsEquiv X i.rep (s i j))) :
    ∀ A x, P A x := by
  have simple (i : SimpleClass C) (x : (J).obj i.rep ⟶ B) : P i.rep x := by
    obtain ⟨y, rfl⟩ := (columnsEquiv X i.rep).surjective x
    have hy : y ∈ Submodule.span R (Set.range (s i)) := by rw [hs]; exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y h => obtain ⟨j,rfl⟩ := h; exact gen i j
    | zero => rw [map_zero]; exact zero _
    | add a b _ _ ha hb => rw [map_add]; exact add _ _ _ ha hb
    | smul a y _ h =>
      rw [regular_left, outer_left]
      exact scalar _ _ _ h
  intro A x
  obtain ⟨m, v, ⟨e⟩⟩ := (IsMultifusionCategory.semisimple (k := ℂ) A).exists_rep_decomposition
  let W := fun j => (v j).rep
  let a := fun j => e.hom ≫ biproduct.π W j
  let b := fun j => biproduct.ι W j ≫ e.inv
  have eq : ∑ j, (J).map (a j) ≫ (J).map (b j) ≫ x = x := by
    simp only [a, b, ← Functor.map_comp_assoc, Category.assoc, ← Preadditive.sum_comp,
      ← Functor.map_sum, ← Preadditive.comp_sum]
    simp only [← Category.assoc, ← Preadditive.sum_comp]
    rw [biproduct.total, Category.comp_id, Iso.hom_inv_id, (J).map_id, Category.id_comp]
  rw [← eq]
  exact Finset.sum_induction _ _ (add A) (zero A) (fun j _ => pre _ _ _ _ (simple (v j) _))

variable (V : C) {A D U : C}

/-- A point in the free bimodule with the two outside columns displayed. -/
def wrap (v : U ⟶ (A ⊗ V) ⊗ D) (x : (J).obj A ⟶ B) (y : (J).obj D ⟶ B) :
    (J).obj U ⟶ (freeBimod B ((J).obj V)).X :=
  (J).map v ≫ IndTensor.pair (IndTensor.pair x (𝟙 ((J).obj V))) y

theorem exists_wrap (f : (J).obj U ⟶ (freeBimod B ((J).obj V)).X) :
    ∃ (A D : C) (v : U ⟶ (A ⊗ V) ⊗ D) (x : (J).obj A ⟶ B) (y : (J).obj D ⟶ B),
      wrap X V v x y = f := by
  obtain ⟨T,D,t,y,v,rfl⟩ := IndTensor.exists_pair (X := B ⊗ (J).obj V) (Y := B) f
  obtain ⟨A,W,x,w,u,rfl⟩ := IndTensor.exists_pair (X := B) (Y := (J).obj V) t
  obtain ⟨a,rfl⟩ := (J).map_surjective w
  refine ⟨A,D,v ≫ (u ≫ A ◁ a) ▷ D,x,y,?_⟩
  rw [wrap, Functor.map_comp, Category.assoc, IndTensor.pair_pre_left,
    Functor.map_comp, Category.assoc, IndTensor.pair_pre_right, Category.comp_id]

theorem left_free (a : 𝟙_ (Ind C) ⟶ B) :
    Invariant.left B (freeBimod B ((J).obj V)) a =
      Invariant.left B Reg a ▷ (J).obj V ▷ B := by
  change (λ_ ((B ⊗ (J).obj V) ⊗ B)).inv ≫ a ▷ _ ≫ extend B (freeLeft B ((J).obj V)) =
    ((λ_ B).inv ≫ a ▷ B ≫ MonObj.mul (X := B)) ▷ (J).obj V ▷ B
  unfold extend freeLeft
  monoidal

theorem right_free (a : 𝟙_ (Ind C) ⟶ B) :
    Invariant.right B (freeBimod B ((J).obj V)) a =
      (B ⊗ (J).obj V) ◁ Invariant.right B Reg a := by
  change (ρ_ ((B ⊗ (J).obj V) ⊗ B)).inv ≫ _ ◁ a ≫ right B (B ⊗ (J).obj V) =
    (B ⊗ (J).obj V) ◁ ((ρ_ B).inv ≫ B ◁ a ≫ MonObj.mul (X := B))
  unfold right
  monoidal

variable (v : U ⟶ (A ⊗ V) ⊗ D) (x : Ind.yoneda.obj A ⟶ total X) (y : Ind.yoneda.obj D ⟶ total X)

theorem wrap_eq : wrap X V v x y =
    (J).map v ≫ IndTensor.pair
      (IndTensor.pair (𝟙 ((J).obj A)) (𝟙 ((J).obj V))) (𝟙 ((J).obj D)) ≫
        (x ▷ (J).obj V ⊗ₘ y) := by
  change _ = _ ≫ _ ≫ IndTensor.push (IndTensor.push x (𝟙 ((J).obj V))) y
  rw [IndTensor.pair_push, IndTensor.pair_push, Category.id_comp, Category.id_comp, Category.id_comp]
  rfl

theorem wrap_add_left (x' : (J).obj A ⟶ B) :
    wrap X V v (x + x') y = wrap X V v x y + wrap X V v x' y := by
  simp only [wrap_eq, MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.add_tensor,
    Preadditive.comp_add]

theorem wrap_add_right (y' : (J).obj D ⟶ B) :
    wrap X V v x (y + y') = wrap X V v x y + wrap X V v x y' := by
  simp only [wrap_eq, MonoidalPreadditive.tensor_add, Preadditive.comp_add]

theorem wrap_pre_left {A' : C} (a : A' ⟶ A) (w : U ⟶ (A' ⊗ V) ⊗ D) :
    wrap X V w ((J).map a ≫ x) y = wrap X V (w ≫ a ▷ V ▷ D) x y := by
  rw [wrap, wrap, Functor.map_comp, Category.assoc, IndTensor.pair_pre_left,
    IndTensor.pair_pre_left]

theorem wrap_pre_right {D' : C} (b : D' ⟶ D) (w : U ⟶ (A ⊗ V) ⊗ D') :
    wrap X V w x ((J).map b ≫ y) = wrap X V (w ≫ (A ⊗ V) ◁ b) x y := by
  rw [wrap, wrap, Functor.map_comp, Category.assoc, IndTensor.pair_pre_right]

local notation "P" => freeBimod (total X) (Ind.yoneda.obj V)

/-- Left scalar multiplication on the first column is the first enveloping action. -/
theorem wrap_left (r : R) :
    wrap X V v (x ≫ Invariant.left B Reg (scalarPoint X r)) y =
      wrap X V v x y ≫ (outer X P (r ⊗ₜ[ℂ] (1 : R))).asHom := by
  rw [outer_left, left_free, wrap, wrap, Category.assoc]
  change _ = _ ≫ _ ≫ IndTensor.push
    (IndTensor.push (Invariant.left B Reg (scalarPoint X r)) (𝟙 ((J).obj V))) (𝟙 B)
  rw [IndTensor.pair_push, IndTensor.pair_push, Category.comp_id, Category.comp_id]

/-- The other copy acts on the last column. -/
theorem wrap_right (r : R) :
    wrap X V v x (y ≫ Invariant.left B Reg (scalarPoint X r)) =
      wrap X V v x y ≫ (outer X P ((1 : R) ⊗ₜ[ℂ] r)).asHom := by
  rw [outer_tmul, scalarPoint_one, Invariant.left_one, Category.comp_id,
    right_free, Invariant.regular, wrap, wrap, Category.assoc]
  change _ = _ ≫ _ ≫ IndTensor.push (𝟙 (B ⊗ (J).obj V))
    (Invariant.right B Reg (scalarPoint X r))
  rw [IndTensor.pair_push, Category.comp_id]

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
