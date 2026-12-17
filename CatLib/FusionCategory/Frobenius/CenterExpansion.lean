/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:59:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ActionIteration
public import CatLib.FusionCategory.Frobenius.SourceBasis
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.NumberTheory.FinitePlaceExtension

/-! # Uniform coefficients for all powers of the diagonal action

Use the finite list of simple objects of the center, with multiplicities
allowed to grow with the tensor exponent. A single scalar clears all
composition-dual rows. This is the estimate in §8.1 of Hexagon 2612.01644v2.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DiagonalObject
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod Classical NNReal TensorProduct
attribute [local instance] FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe l v
variable (k : Type l) [Field k] [IsAlgClosed k] {C E : Type*} [Category.{v} C] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k E] [Fintype (SimpleClass C)]
    (T : DeligneTensorProduct.{v, max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]

local notation "J" => T.tensor.obj
local notation "B" => obj k T
local notation "H" => pair k T

attribute [local instance] centerRigid

variable {Word : E → Prop} (s : WordMoves Word)
local notation "L" => SimpleClass (Center C)

omit [Fintype (SimpleClass C)] [IsAlgClosed k] [T.tensor.obj.Monoidal] in
theorem map_smul_right {X Y A D : C} (z : k) (x : X ⟶ Y) (y : A ⟶ D) :
    (J).map (x ×ₘ (z • y).mop) = z • (J).map (x ×ₘ y.mop) := by
  rw [← deligneHom_tmul, ← deligneHom_tmul, TensorProduct.tmul_smul, map_smul]

variable {Allowed : Center C → Prop}
    (hp : ∀ {A : Center C}, Allowed A → Word (pair k T A.1))
    (hmul : ∀ {A D}, Allowed A → Allowed D → Allowed (A ⊗ D))
    (hj : ∀ {A D}, Allowed A → Allowed D → s.good (join k T A.1 D.1))

include hmul in
omit [Fintype (SimpleClass C)] [IsAlgClosed k] [T.tensor.obj.Monoidal] in
theorem power_lift {U : Center C} (hU : Allowed U) (n : ℕ) :
    ∃ V : Center C, Allowed V ∧ V.1 = power U.1 n := by
  induction n with
  | zero => exact ⟨U, hU, rfl⟩
  | succ n ih =>
    obtain ⟨V, hV, h⟩ := ih
    exact ⟨V ⊗ U, hmul hV hU, congrArg (· ⊗ U.1) h⟩

include hp hmul hj in
omit [Fintype (SimpleClass C)] [IsAlgClosed k] in
theorem collect_good {U : Center C} (hU : Allowed U) {W : E} (hW : Word W) (n : ℕ) :
    s.good (collect k T U.1 W n) := by
  have hu := hp hU
  induction n with
  | zero => exact s.id (s.tensor hu hW)
  | succ n ih =>
    obtain ⟨V, hV, hv⟩ := power_lift (k := k) hmul hU n
    have h₁ : Word (H (power U.1 n)) := hv ▸ hp hV
    have h₂ : s.good (join k T U.1 (power U.1 n)) := by rw [← hv]; exact hj hU hV
    rw [collect, ← id_tensorHom, ← tensorHom_id]
    exact s.comp (s.prod (s.id hu) ih)
      (s.comp (s.assoc hu h₁ hW).2 (s.prod h₂ (s.id hW)))

/-- The lifts required from the two copies of the center are only
products of the dual of a column and the corresponding scaled row. -/
def ClearedRows (Allowed : Center C → Prop) (z : k) : Prop :=
  ∀ U : Center C, Allowed U → ∃ a : BlockFrame SimpleClass.rep U,
    ∀ j, s.good (z • (J).map (rightAdjointMate (a.ι j).f ×ₘ (a.π j).f.mop))

omit [Fintype (SimpleClass C)] [IsAlgClosed k] [T.tensor.obj.Monoidal] in
theorem rows_of_frame (z : k)
    (r : ∀ ⦃A D : Center C⦄, (A ⟶ D) → ℝ≥0)
    (w : AbsoluteValue k ℝ≥0) (K : ℝ≥0) (hz : w z * K ≤ 1)
    (scalar : ∀ {A D : Center C} (c : k) (f : A ⟶ D), r (c • f) = w c * r f)
    (simple : ∀ j : SimpleClass (Center C), Allowed j.rep)
    (lift : ∀ {A D : Center C}, Allowed A → Allowed D → ∀ (b : D ⟶ A) (a : A ⟶ D), r b ≤ 1 → r a ≤ 1 →
      s.good ((J).map (b.fᘁ ×ₘ a.f.mop)))
    (frame : ∀ U : Center C, BlockFrame SimpleClass.rep U)
    (col : ∀ U j, r ((frame U).ι j) ≤ 1) (row : ∀ U j, r ((frame U).π j) ≤ K) :
    ClearedRows k T s Allowed z := by
  intro U hU
  refine ⟨frame U, fun j ↦ ?_⟩
  rw [← map_smul_right]
  exact lift hU (simple _) _ (z • (frame U).π j) (col U j)
    ((scalar _ _).le.trans ((mul_le_mul_right (row U j) _).trans hz))

variable {z : k}
include hp hmul hj in
theorem expansion (hc : ClearedRows k T s Allowed z) {U : Center C} (hU : Allowed U)
    {W : E} (hW : Word W) (q : W ⟶ B) (i : B ⟶ W)
    (m : ℕ) (hm : 0 < m) :
    ∃ (n : ℕ) (j : Fin n → L)
      (g : ∀ a, actionWord (H U.1) W m ⟶ H (j a).rep.1 ⊗ W),
      (∀ a, s.good (z • g a)) ∧
        iteratedAction (action k T U.1) q m ≫ i =
          ∑ a, g a ≫ H (j a).rep.1 ◁ q ≫ action k T (j a).rep.1 ≫ i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨V, hv, hV⟩ := power_lift (k := k) hmul hU n
  have step (A : C) (e : V.1 = A)
      (l : actionWord (H U.1) W (n+1) ⟶ H A ⊗ W) (hl : s.good l) :
      ∃ (N : ℕ) (j : Fin N → L) (g : ∀ a, actionWord (H U.1) W (n+1) ⟶ H (j a).rep.1 ⊗ W),
        (∀ a, s.good (z • g a)) ∧
          (l ≫ H A ◁ q ≫ action k T A) ≫ i =
            ∑ a, g a ≫ H (j a).rep.1 ◁ q ≫ action k T (j a).rep.1 ≫ i := by
    subst A
    obtain ⟨a, ha⟩ := hc V hv
    have id : ∑ j, (a.π j).f ≫ (a.ι j).f = 𝟙 V.1 := by
      have h := congrArg (fun f ↦ (Center.forget C).map f) a.total
      simp only [CategoryTheory.Functor.map_sum, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_id] at h
      exact h
    refine ⟨a.size, a.label, fun j ↦ l ≫ (J).map (rightAdjointMate (a.ι j).f ×ₘ (a.π j).f.mop) ▷ W, ?_, ?_⟩
    · intro j
      rw [← Linear.comp_smul, ← MonoidalLinear.smul_whiskerRight, ← tensorHom_id]
      exact s.comp hl (s.prod (ha j) (s.id hW))
    · rw [← action_sum k T V.1 (fun j ↦ (a.label j).rep.1)
          (fun j ↦ (a.ι j).f) (fun j ↦ (a.π j).f) id, Preadditive.comp_sum,
          Preadditive.comp_sum, Preadditive.sum_comp]
      apply Finset.sum_congr rfl
      intro j _
      rw [whisker_exchange_assoc]
      simp only [Category.assoc]
  rw [iteratedAction_eq]
  exact step _ hV _ (collect_good k T s hp hmul hj hU hW n)

end CatLib.Frobenius.DiagonalObject
