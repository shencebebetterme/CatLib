/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:05:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PortModels

/-! # Ribbon tests for the four arities of packed operations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] {k : Type} [Field k] [FusionCategory k C]
    [BraidedCategory C]
open scoped MonoidalCategory
open Function Bundle LocalTensor PlacePermutation TensorAxes
variable {I E : Type} {d : I → ℕ} (Y : ∀ i, Bundle C (Fin (d i)))
    (p : PivotalStructure C) (R : ExtraArrows C) (w : AbsoluteValue k ℝ≥0) (δ : k)

namespace OnPorts
open Module
open scoped TensorProduct
variable {Y p R w δ} {V W Z : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]
    (i j l : I) (a : Basis (Fin (d i)) k V) (b : Basis (Fin (d j)) k W)
    (z : Basis (Fin (d l)) k Z)

theorem constant (f : V) {F} (hF : Expansion p R w .one (Y i).tag F)
    (ht : ∀ r, F ≫ (Y i).row r = a.repr f r • 𝟙 (𝟙_ C)) :
    OnPorts Y p R w δ (PackedBlock.constant d i a f).tensor := by
  intro E _ c O U o u
  obtain ⟨h,ho⟩ := o.one ⟨i,by change i ∈ ({i} : Finset I); simp⟩
  rw [h,Nat.sub_self,pow_zero,inv_one,one_smul]
  refine ⟨_,_,u.none.2,ho,F,hF,fun x _ => ?_⟩
  dsimp only [Bundle.empty]
  rw [Category.id_comp]
  exact ht _

theorem bilinear (L : V →ₗ[k] W →ₗ[k] Z) {F}
    (hF : Expansion p R w (.prod (Y i).tag (Y j).tag) (Y l).tag F)
    (ht : ∀ r t s, ((λ_ (𝟙_ C)).inv ≫ ((Y i).col r ⊗ₘ (Y j).col t)) ≫ F ≫
      (Y l).row s = z.repr (L (a r) (b t)) s • 𝟙 (𝟙_ C)) :
    OnPorts Y p R w δ (PackedBlock.bilinear d i j l a b z L).tensor := by
  intro E _ c O U o u
  obtain ⟨h,ho⟩ := o.one ⟨l,by change l ∈ ({i,j,l} : Finset I); simp⟩
  obtain ⟨_,hu⟩ := u.two ⟨i,by change i ∈ ({i,j,l} : Finset I); simp⟩
    ⟨j,by change j ∈ ({i,j,l} : Finset I); simp⟩
  rw [h,Nat.sub_self,pow_zero,inv_one,one_smul]
  exact ⟨_,_,hu,ho,F,hF,fun _ _ => ht _ _ _⟩

theorem pairing (L : V →ₗ[k] W →ₗ[k] k) {F}
    (hF : Expansion p R w (.prod (Y i).tag (Y j).tag) .one F)
    (ht : ∀ r t, ((λ_ (𝟙_ C)).inv ≫ ((Y i).col r ⊗ₘ (Y j).col t)) ≫ F =
      L (a r) (b t) • 𝟙 (𝟙_ C)) :
    OnPorts Y p R w δ (PackedBlock.pairing d i j a b L).tensor := by
  intro E _ c O U o u
  obtain ⟨h,ho⟩ := o.none
  obtain ⟨_,hu⟩ := u.two ⟨i,by change i ∈ ({i,j} : Finset I); simp⟩
    ⟨j,by change j ∈ ({i,j} : Finset I); simp⟩
  rw [h,Nat.zero_sub,pow_zero,inv_one,one_smul]
  refine ⟨_,_,hu,ho,F,hF,fun x y => ?_⟩
  dsimp only [Bundle.empty]
  rw [Category.comp_id]
  exact ht _ _

theorem twoOutput (hδ : δ ≠ 0) (v : V ⊗[k] W) {F}
    (hF : Expansion p R w .one (.prod (Y i).tag (Y j).tag) F)
    (ht : ∀ r t, F ≫ ((Y i).row r ⊗ₘ (Y j).row t) ≫ (λ_ (𝟙_ C)).hom =
      (a.tensorProduct b).repr v (r,t) • 𝟙 (𝟙_ C)) :
    OnPorts Y p R w δ (PackedBlock.twoOutput d i j a b (δ • v)).tensor := by
  intro E _ c O U o u
  obtain ⟨h,ho⟩ := o.two ⟨i,by change i ∈ ({i,j} : Finset I); simp⟩
    ⟨j,by change j ∈ ({i,j} : Finset I); simp⟩
  rw [h,show 2 - 1 = 1 from rfl,pow_one]
  refine ⟨_,_,u.none.2,ho,F,hF,fun x y => ?_⟩
  dsimp only [Bundle.empty,Pi.smul_apply,PackedBlock.twoOutput,PackedBlock.build,
    TensorAxes.pack,Matrix.of_apply]
  have eq (t) : δ⁻¹ • (a.tensorProduct b).repr (δ • v) t = (a.tensorProduct b).repr v t := by
    rw [map_smul,Finsupp.smul_apply,inv_smul_smul₀ hδ]
  rw [Category.id_comp,eq]
  exact ht _ _

end OnPorts
end CatLib.Frobenius.Contraction
