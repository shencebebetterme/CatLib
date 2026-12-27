/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:17:14 +08:00
-/
module

public import CatLib.ModularFunctor.GradedDiagonal
public import CatLib.ModularFunctor.SectorBlocks

/-! # Stabilization of characteristic sectors

The block obtained by adjoining any diagonal unit matrix has one
characteristic extension of each old degree. The fixed-degree surgery
scalar in that extension equals the original one.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor.GradedSurgery
open CategoryTheory MonoidalCategory Matrix FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {ι κ G : Type*} [Fintype ι] [Fintype κ] [CommGroup G]
    {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {c : G}

theorem characteristic_blocks_iff (x : ι ⊕ κ → G) :
    IsCharacteristic (fromBlocks A 0 0 B) c x ↔
      IsCharacteristic A c (x ∘ Sum.inl) ∧ IsCharacteristic B c (x ∘ Sum.inr) := by
  simp only [IsCharacteristic, Sum.forall, Fintype.prod_sum_type, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zpow_zero,
    Finset.prod_const_one, one_mul, mul_one, Function.comp_apply]

/-- The characteristic extension of a degree is unique. -/
def stabilizationEquiv [DecidableEq κ] {a : κ → ℤ} (ha : ∀ i, IsUnit (a i)) :
    {y : ι → G // IsCharacteristic A c y} ≃
      {x : ι ⊕ κ → G // IsCharacteristic (fromBlocks A 0 0 (diagonal a)) c x} where
  toFun y := ⟨Sum.elim y.val (fun _ => c), characteristic_blocks_iff _ |>.mpr
    ⟨y.property, (characteristic_diagonal_iff ha _).mpr rfl⟩⟩
  invFun x := ⟨x.val ∘ Sum.inl, (characteristic_blocks_iff _ |>.mp x.property).1⟩
  left_inv _ := rfl
  right_inv x := by
    have h := (characteristic_diagonal_iff ha _).mp
      (characteristic_blocks_iff _ |>.mp x.property).2
    apply Subtype.ext
    funext i
    cases i with
    | inl _ => rfl
    | inr j => exact (congrFun h j).symm

private theorem signature_blocks [DecidableEq ι] [DecidableEq κ] [de : DecidableEq (ι ⊕ κ)] :
    ((fromBlocks A 0 0 B).map (Int.cast : ℤ → ℝ)).signature =
      (A.map (Int.cast : ℤ → ℝ)).signature + (B.map (Int.cast : ℤ → ℝ)).signature := by
  rw [Subsingleton.elim de (instDecidableEqSum)]
  simp only [signature, fromBlocks_map, Matrix.map_zero _ Int.cast_zero,
    posInertia_fromBlocks_zero, negInertia_fromBlocks_zero, Nat.cast_add]
  ring

variable {k L C : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [CommGroup L] [Fintype L] [Category* C] [BraidedFusionCategory k C]
    [Fintype (SimpleClass C)] [Finite G]
    (r : RibbonStructure C) (hm : r.IsModular k) (γ : FusionGrading k C G)
    (q : PreMetricForm k L) (e : L ≃ SimpleClass C) (d : L →* G)
    (he : ∀ l, γ.degree (e l) = d l)
    (hmul : ∀ x y, Nonempty ((e x).rep ⊗ (e y).rep ≅ (e (x * y)).rep))
    (hd : ∀ l, ribbonSimpleDimensionOver k r (e l) = 1)
    (ht : ∀ l, twistScalar k r (e l) = (q.q l : k))
    (hc : c * c = 1)
    (htc : ∀ χ : G →* kˣ, r.θ.hom.app (γ.characterObject (r.isMugerNondegenerate_of_isModular k hm) χ) =
      (χ c : k) • 𝟙 _)
    (D : kˣ) (hD : (D : k) ^ 2 = ∑ i, ribbonSimpleDimensionOver k r i ^ 2)
    [LinearOrder ι] [LinearOrder κ] [LinearOrder (ι ⊕ κ)]

include he hmul hd ht hc htc hD

/-- All old degrees, including those of vanishing sectors, obey the stabilization rule. -/
theorem surgerySector_stabilization (hA : A.IsSymm)
    {a : κ → ℤ} (ha : ∀ i, IsUnit (a i)) (y : ι → G) :
    surgerySector r hm γ D (fromBlocks A 0 0 (diagonal a)) (Sum.elim y (fun _ => c)) =
      surgerySector r hm γ D A y := by
  have hd' : ∀ i, ribbonSimpleDimensionOver k r i = 1 := e.surjective.forall.mpr hd
  have hs : pointedSector r γ (fromBlocks A 0 0 (diagonal a)) (Sum.elim y (fun _ => c)) =
      pointedSector r γ A y * ∏ j, gaussSector r γ c (a j) := by
    rw [← pointedSector_diagonal r γ hd' a (fun _ => c)]
    simp only [pointedSector_of_labels r γ q e d he hmul hd ht]
    exact q.colourSector_blocks d hA (isSymm_diagonal a) _ _
  let : DecidableEq (ι ⊕ κ) := LinearOrder.toDecidableEq
  unfold surgerySector
  rw [Fintype.card_sum, hs, signature_blocks, diagonal_signature ha, neg_add, ← sub_eq_add_neg]
  exact graded_blowups r hm γ ha hc htc D hD Finset.univ _ _ _

end CatLib.ModularFunctor.GradedSurgery
