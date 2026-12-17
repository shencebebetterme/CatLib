/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:06:22 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Bubble
public import CatLib.CategoryTheory.Semisimple.Closure
public import CatLib.CategoryTheory.Semisimple.CompositionSewing

/-! # Cutting and sewing with trace-dual tensors

The linear operations underlying Douglas–Reutter, Figures 13–14.
A cut through a simple label is weighted by its trace dimension.
More generally a family of nonsimple intermediate labels gives a
section of composition when its weighted multiplicities compute the
dimensions of simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicTrace
open CategoryTheory TwoCategory.StateSum.TenJ
open scoped Classical TensorProduct DirectSum
variable {k C : Type*} [Field k] [Category* C] [Abelian C] [Linear k C]
  [LocallyFinite k C] (t : CyclicTrace k C k) (X Y P : C)
  [(t.contraction P Y).IsPerfPair]

/-- Insert the canonical copairing between `Y ⟶ P` and `P ⟶ Y` at the
end of `u : X ⟶ Y`. -/
def cut : (X ⟶ Y) →ₗ[k] (X ⟶ P) ⊗[k] (P ⟶ Y) where
  toFun u := TensorProduct.map (Linear.leftComp k P u) LinearMap.id
    ((TensorProduct.comm k _ _) (cup (t.contraction P Y)))
  map_add' u v := by
    generalize TensorProduct.comm k _ _ (cup (t.contraction P Y)) = z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      change ((u + v) ≫ a) ⊗ₜ[k] b = (u ≫ a) ⊗ₜ[k] b + (v ≫ a) ⊗ₜ[k] b
      rw [Preadditive.add_comp, TensorProduct.add_tmul]
    | add a b ha hb => simp only [map_add, ha, hb]; abel
  map_smul' r u := by
    generalize TensorProduct.comm k _ _ (cup (t.contraction P Y)) = z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      change ((r • u) ≫ a) ⊗ₜ[k] b = r • ((u ≫ a) ⊗ₜ[k] b)
      rw [Linear.smul_comp, TensorProduct.smul_tmul']
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]

theorem cut_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι k (P ⟶ Y)) (u : X ⟶ Y) :
    t.cut X Y P u =
      ∑ j, (u ≫ (t.contraction P Y).toPerfPair.symm (b.coord j)) ⊗ₜ[k] b j := by
  change TensorProduct.map _ _ (TensorProduct.comm k _ _ (cup _)) = _
  rw [cup_eq_sum _ b, map_sum, map_sum]
  simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul]
  rfl

/-- Pair a cut against a composable pair on the opposite side. -/
def testPair (a : P ⟶ X) (b : Y ⟶ P) : (X ⟶ P) ⊗[k] (P ⟶ Y) →ₗ[k] k :=
  (TensorProduct.lift ((t.contraction X P a).smulRight (t.contraction P Y b)))

omit [LocallyFinite k C] [(t.contraction P Y).IsPerfPair] in
theorem testPair_tmul (a : P ⟶ X) (b : Y ⟶ P) (x : X ⟶ P) (y : P ⟶ Y) :
    t.testPair X Y P a b (x ⊗ₜ[k] y) =
      t.tr P (a ≫ x) * t.tr Y (b ≫ y) := rfl

/-- Cutting is adjoint to composition with respect to the two trace pairings. -/
theorem cut_transpose (a : P ⟶ X) (b : Y ⟶ P) (u : X ⟶ Y) :
    t.testPair X Y P a b (t.cut X Y P u) = t.tr Y ((b ≫ a) ≫ u) := by
  let d := Module.finBasis k (P ⟶ Y)
  rw [t.cut_apply X Y P d, map_sum, Category.assoc]
  change _ = t.contraction P Y b (a ≫ u)
  conv_rhs => rw [← d.sum_repr (a ≫ u), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [testPair_tmul, ← Category.assoc, map_smul, smul_eq_mul]
  have e := LinearMap.congr_fun (LinearMap.apply_symm_toPerfPair_self
    (t.contraction P Y) (d.coord j)) (a ≫ u)
  rw [t.contraction_apply, Module.Basis.coord_apply] at e
  rw [e]
  rfl

section
variable {I : Type*} (R : I → C)

/-- Channels through the family `R`, with no simplicity or disjointness condition. -/
abbrev Channels (k : Type*) [Field k] [Linear k C] (X Y : C) (R : I → C) :=
  ⨁ i, (X ⟶ R i) ⊗[k] (R i ⟶ Y)

/-- Sew along a family of intermediate objects by ordinary composition. -/
def sew (k : Type*) [Field k] [Linear k C] (X Y : C) (R : I → C) :
    Channels k X Y R →ₗ[k] (X ⟶ Y) :=
  DirectSum.toModule k _ _ fun i => TensorProduct.lift (Linear.comp (S := k) X (R i) Y)

omit [LocallyFinite k C] in
theorem sew_single (i : I) (u : X ⟶ R i) (v : R i ⟶ Y) :
    sew k X Y R (DirectSum.lof k _ _ i (u ⊗ₜ[k] v)) = u ≫ v := by
  simp [sew]

variable [Fintype I] [∀ i, (t.contraction (R i) Y).IsPerfPair] (w : I → k)

/-- The section candidate inserts the cut tensor weighted by `w i` in each slot. -/
def splitChannels : (X ⟶ Y) →ₗ[k] Channels k X Y R :=
  ∑ i, w i • (DirectSum.lof k I _ i).comp (t.cut X Y (R i))

theorem sew_splitChannels [IsAlgClosed k] (ss : IsFiniteSemisimple Y) (nd : t.radical Y Y = ⊥)
    (mass : ∀ (Z : C) [Simple Z],
      ∑ i, w i * (Module.finrank k (R i ⟶ Z) : k) = t.tr Z (𝟙 Z)) (u : X ⟶ Y) :
    sew k X Y R (t.splitChannels X Y R w u) = u := by
  let b := fun i => Module.finBasis k (R i ⟶ Y)
  have h := t.sum_bubble R w ss nd mass b
  simp only [splitChannels, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_sum, map_smul]
  refine Eq.trans ?_ ((congrArg (fun a => u ≫ a) h).trans (Category.comp_id u))
  simp only [Preadditive.comp_sum, Linear.comp_smul, bubble]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [t.cut_apply X Y _ (b i), map_sum, map_sum]
  simp only [sew_single, Category.assoc]

end

/-- On the simple skeleton sewing is invertible. Its inverse cuts each
channel with the weight `tr (𝟙 i.rep)`, as in DR Figure 14. -/
theorem simple_inverse [IsAlgClosed k] [Fintype (SimpleClass C)]
    [∀ i : SimpleClass C, (t.contraction i.rep Y).IsPerfPair]
    (ss : IsFiniteSemisimple Y) (nd : t.radical Y Y = ⊥) (u : X ⟶ Y) :
    (Semisimple.compositionSewEquiv k (fun i => finrank_endomorphism_simple_eq_one k i.rep)
      X Y ss).symm u =
    t.splitChannels X Y SimpleClass.rep (fun i => t.tr i.rep (𝟙 _)) u := by
  apply (Semisimple.compositionSewEquiv k (fun i => finrank_endomorphism_simple_eq_one k i.rep)
    X Y ss).injective
  rw [LinearEquiv.apply_symm_apply]
  symm
  apply t.sew_splitChannels X Y SimpleClass.rep (fun i => t.tr i.rep (𝟙 _)) ss nd _ u
  intro Z s
  simp_rw [mul_comm (t.tr _ _)]
  exact TwoCategory.StateSum.trace_id_simples t (IsFiniteSemisimple.of_simple Z)

end CatLib.CyclicTrace
