/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 20:39:17 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.RegularHom
public import Mathlib.CategoryTheory.Idempotents.Basic

/-! # Complementary retracts and additive dimension functions

An idempotent complete preadditive category supplies a complementary
summand to every retract. The resulting bicone computes dimensions of
Hom spaces after any additive functor.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits
namespace CatLib

variable {B : Type*} [Category* B] [Preadditive B]

/-- Split off a complementary retract, recording the vertex and the sum of the two projections. -/
theorem exists_complementary_bicone [IsIdempotentComplete B] {J A : B} (t : Retract J A) :
    ∃ (G : B) (b : BinaryBicone J G), b.pt = A ∧ b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt := by
  let e := t.r ≫ t.i
  have ee : e ≫ e = e := by simp [e, Category.assoc, t.retract_assoc]
  have idp : (𝟙 A - e) ≫ (𝟙 A - e) = 𝟙 A - e := by simp [Preadditive.sub_comp, Preadditive.comp_sub, ee]
  obtain ⟨G,i,r,hi,hp⟩ := IsIdempotentComplete.idempotents_split A _ idp
  have iz : t.i ≫ r = 0 := by
    apply_fun (· ≫ r) at hp
    have h : t.i ≫ (𝟙 A - e) = 0 := by simp [e, Preadditive.comp_sub, ← Category.assoc]
    calc
      _ = t.i ≫ ((r ≫ i) ≫ r) := by simp [hi]
      _ = (t.i ≫ (𝟙 A - e)) ≫ r := by rw [hp, Category.assoc]
      _ = _ := by rw [h, zero_comp]
  have rz : i ≫ t.r = 0 := by
    have h : (𝟙 A - e) ≫ t.r = 0 := by simp [e, Preadditive.sub_comp, Category.assoc]
    calc
      _ = i ≫ (r ≫ i) ≫ t.r := by simp [← Category.assoc, hi]
      _ = _ := by rw [hp, h, comp_zero]
  let b : BinaryBicone J G := ⟨A,t.r,r,t.i,i,t.retract,iz,rz,hi⟩
  exact ⟨G,b,rfl,by change e + r ≫ i = _; rw [hp]; abel⟩

variable (k : Type*) [Field k] {T : Type*} [Category* T] [Preadditive T] [Linear k T]

/-- A splitting of the identity decomposes every Hom space into its two summands. -/
def homToBiconeEquiv {J G : T} (b : BinaryBicone J G)
    (total : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt) (X : T) :
    (X ⟶ b.pt) ≃ₗ[k] (X ⟶ J) × (X ⟶ G) where
  toFun f := (f ≫ b.fst, f ≫ b.snd)
  invFun v := v.1 ≫ b.inl + v.2 ≫ b.inr
  left_inv f := by
    change (f ≫ b.fst) ≫ b.inl + (f ≫ b.snd) ≫ b.inr = f
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, total, Category.comp_id]
  right_inv v := by ext <;> simp [Preadditive.add_comp, Category.assoc]
  map_add' f g := by ext <;> simp
  map_smul' r f := by ext <;> simp

theorem mapBicone_total {J G : B} (b : BinaryBicone J G)
    (total : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt) (H : B ⥤ T) [H.Additive] :
    (H.mapBinaryBicone b).fst ≫ (H.mapBinaryBicone b).inl +
      (H.mapBinaryBicone b).snd ≫ (H.mapBinaryBicone b).inr = 𝟙 _ := by
  change H.map b.fst ≫ H.map b.inl + H.map b.snd ≫ H.map b.inr = 𝟙 (H.obj b.pt)
  rw [← H.map_comp, ← H.map_comp, ← H.map_add, total, H.map_id]

variable {C : Type*} [Category* C] [IsAlgClosed k] [FusionCategory k C] [Fintype (SimpleClass C)]

theorem regularHomWeight_bicone (F : C ⥤ T) [∀ X Y : T, Module.Finite k (X ⟶ Y)]
    {J G : T} (b : BinaryBicone J G) (total : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt) :
    regularHomWeight k F b.pt = regularHomWeight k F J + regularHomWeight k F G := by
  unfold regularHomWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(homToBiconeEquiv k b total (F.obj i.rep)).finrank_eq, Module.finrank_prod, Nat.cast_add, mul_add]

theorem fusionFPDim_bicone {J G : C} (b : BinaryBicone J G)
    (total : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt) :
    fusionFPDim k b.pt = fusionFPDim k J + fusionFPDim k G := by
  rw [fusionFPDim_sum_simples, fusionFPDim_sum_simples k J, fusionFPDim_sum_simples k G, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(homToBiconeEquiv k b total i.rep).finrank_eq, Module.finrank_prod, Nat.cast_add, add_mul]

end CatLib
