/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:26:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TurnRetract

/-! # Resolving the identity by tensors of twist eigenmaps -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Intervals
open BraidPadding (fullTwist full_pure)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype I] {F : I → C} {X Y Z : C} {i d n m : ℕ}

open Boundary FusionCenter
namespace Slots
variable {J : Type*} {D : J → C} (t : BraidingTwist C) (Y : C)

theorem resolution (X : C) :
    ∃ (n : ℕ) (f : Fin n → (X ⟶ X)), (∑ i, f i = 𝟙 X) ∧
      ∀ i, ∃ c : ℂ, c ≠ 0 ∧ t.θ.inv.app X ≫ f i = c • f i := by
  obtain ⟨n,s,⟨e⟩⟩ := exists_rep_decomposition ℂ X
  let W (i : Fin n) := (s i).rep
  let a (i) := biproduct.ι W i ≫ e.inv
  let b (i) := e.hom ≫ biproduct.π W i
  refine ⟨n,fun i => b i ≫ a i,?_,?_⟩
  · simp only [a,b,Category.assoc,← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π W _)]
    rw [← Preadditive.sum_comp,biproduct.total]
    simp
  intro i
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id ℂ
    (show W i ⟶ W i from t.θ.inv.app (W i))
  change c • 𝟙 (W i) = t.θ.inv.app (W i) at hc
  refine ⟨c,?_,?_⟩
  · intro h
    rw [h,zero_smul] at hc
    have eq : 𝟙 (W i) = 0 := by
      have e' := Iso.hom_inv_id_app t.θ (W i)
      rw [← hc,Limits.comp_zero] at e'
      exact e'.symm
    exact (id_nonzero (W i)) eq
  · have nat : b i ≫ t.θ.inv.app (W i) = t.θ.inv.app X ≫ b i := t.θ.inv.naturality _
    rw [← Category.assoc,← nat,← hc,Linear.comp_smul,Category.comp_id,Linear.smul_comp]

inductive Axis (D : J → C) : (l : List J) → (obj D l ⟶ obj D l) → Prop where
  | nil : Axis D [] (𝟙 _)
  | cons {l f} (h : Axis D l f) (j : J) (g : D j ⟶ D j)
      (c : ℂ) (hc : c ≠ 0) (he : t.θ.inv.app (D j) ≫ g = c • g) :
      Axis D (j::l) (f ⊗ₘ g)

theorem axes (l : List J) :
    ∃ (B : Type) (_ : Fintype B) (f : B → (obj D l ⟶ obj D l)),
      (∀ i, Axis t D l (f i)) ∧ ∑ i, f i = 𝟙 _ := by
  induction l with
  | nil => exact ⟨Unit,inferInstance,fun _ => 𝟙 _,fun _ => .nil,by simp⟩
  | cons a l ih =>
    obtain ⟨B,hB,f,hf,hs⟩ := ih
    obtain ⟨n,g,hg,he⟩ := resolution t (D a)
    refine ⟨B × Fin n,inferInstance,fun i => f i.1 ⊗ₘ g i.2,?_,?_⟩
    · rintro ⟨i,j⟩
      obtain ⟨c,hc,eq⟩ := he j
      exact .cons (hf i) a _ c hc eq
    · change _ = 𝟙 (obj D l ⊗ D a)
      rw [Fintype.sum_prod_type,← id_tensorHom_id,← hs,← hg,sum_tensor]
      simp only [tensor_sum]

theorem cover (l : List J) (M : Submodule ℂ (Module.Dual ℂ (𝟙_ C ⟶ obj D l ⊗ Y)))
    (h : ∀ f, Axis t D l f → LinearMap.range (column (f ▷ Y)).dualMap ≤ M) : M = ⊤ := by
  obtain ⟨B,hB,f,hf,hs⟩ := axes (D := D) t l
  apply top_unique
  intro x _
  have eq : ∑ i, (column (f i ▷ Y)).dualMap x = x := by
    ext v
    rw [LinearMap.sum_apply]
    change ∑ i, x (v ≫ f i ▷ Y) = x v
    rw [← map_sum,← Preadditive.comp_sum,← sum_whiskerRight,hs,id_whiskerRight,Category.comp_id]
  exact eq ▸ M.sum_mem (fun i _ => h (f i) (hf i) ⟨x,rfl⟩)

theorem Axis.split {u v : List J} {f} (h : Axis t D (u ++ v) f) :
    ∃ g k, Axis t D u g ∧ Axis t D v k ∧
      f ≫ (cut D u v).hom = (cut D u v).hom ≫ (k ⊗ₘ g) := by
  induction u with
  | nil =>
    refine ⟨_,_,.nil,h,?_⟩
    change f ≫ (ρ_ _).inv = (ρ_ _).inv ≫ (f ⊗ₘ 𝟙 (𝟙_ C))
    rw [tensorHom_id,rightUnitor_inv_naturality]
  | cons a u ih =>
    cases h with
    | @cons _ f hf _ p c hc he =>
      obtain ⟨g,k,hg,hk,eq⟩ := ih hf
      refine ⟨_,_,.cons hg a p c hc he,hk,?_⟩
      change (f ⊗ₘ p) ≫ (cut D u v).hom ▷ D a ≫ (α_ _ _ _).hom =
        ((cut D u v).hom ▷ D a ≫ (α_ _ _ _).hom) ≫ (k ⊗ₘ (g ⊗ₘ p))
      rw [tensorHom_comp_whiskerRight_assoc,eq,Category.assoc,← associator_naturality,
        whiskerRight_comp_tensorHom_assoc]

def correction (D : J → C) (l : List J) := tensorMap (D := D) (E := D)
  (fun j => t.θ.inv.app (D j)) l

theorem Axis.weight {l : List J} {f} (h : Axis t D l f) :
    ∃ c : ℂ, c ≠ 0 ∧ correction t D l ≫ f = c • f := by
  induction h with
  | nil => exact ⟨1,one_ne_zero,by simp [correction,tensorMap]⟩
  | @cons l f h j g c hc he ih =>
    obtain ⟨d,hd,eq⟩ := ih
    refine ⟨d*c,mul_ne_zero hd hc,?_⟩
    change (correction t D l ⊗ₘ t.θ.inv.app (D j)) ≫ (f ⊗ₘ g) = (d*c) • (f ⊗ₘ g)
    rw [tensorHom_comp_tensorHom,eq,he,MonoidalCategory.tensorHom_def,
      MonoidalCategory.tensorHom_def,MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul,mul_smul]
    rfl

end Slots
end CatLib.Frobenius.Disk
