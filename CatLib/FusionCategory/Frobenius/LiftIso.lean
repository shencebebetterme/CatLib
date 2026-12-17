/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:04:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PointReduction
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import CatLib.FusionCategory.Frobenius.InvariantLocalization

/-! # Reflection of isomorphisms by specialization

For a scalar extension over a local ring with rational closed point,
the Hom modules are finite free. Nakayama applied to both composition
maps lifts inverses from the closed point.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RingExtension
open CategoryTheory MonoidalCategory LinearTensorProduct IsLocalRing
open scoped TensorProduct ScalarExtension
set_option backward.isDefEq.respectTransparency false
attribute [local instance] linear monoidalLinear

variable {k : Type*} [Field k] {L : Type*} [CommRing L] [Algebra k L]
    {C : Type*} [Category* C] [Preadditive C] [Linear k C] (φ : L →ₐ[k] k)
variable {X Y : ScalarExtension k L C}

def constant (f : X.right ⟶ Y.right) : X ⟶ Y := pure (1 : L) f

theorem reduce_constant (f : X.right ⟶ Y.right) :
    (reduce C φ).map (constant (X := X) (Y := Y) f) = f := by
  rw [constant, reduce_pure, map_one, one_smul]

variable [IsLocalRing L]

theorem error_mem (f : X ⟶ Y) :
    f - constant ((reduce C φ).map f) ∈
      maximalIdeal L • (⊤ : Submodule L (X ⟶ Y)) := by
  induction f using hom_induction with
  | add f g hf hg =>
    have h : constant (X := X) (Y := Y) ((reduce C φ).map (f + g)) =
        constant ((reduce C φ).map f) + constant ((reduce C φ).map g) := by
      rw [Functor.map_add]
      exact TensorProduct.tmul_add ..
    rw [h, add_sub_add_comm]
    exact Submodule.add_mem _ hf hg
  | tmul a f =>
    have he : (a : L) - algebraMap k L (φ a) ∈ maximalIdeal L := by
      intro hu
      have nz := (IsUnit.map φ hu).ne_zero
      exact nz (by simp)
    have eq : pure (X := X) (Y := Y) a f - constant (φ a • f) =
        (a - algebraMap k L (φ a)) • constant f := by
      change (a : L) ⊗ₜ[k] f - (1 : L) ⊗ₜ[k] (φ a • f) =
        ((a : L) - algebraMap k L (φ a)) • ((1 : L) ⊗ₜ[k] f)
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one, TensorProduct.sub_tmul]
    rw [reduce_pure, eq]
    exact Submodule.smul_mem_smul he Submodule.mem_top

theorem kernel_mem {f : X ⟶ Y} (h : (reduce C φ).map f = 0) :
    f ∈ maximalIdeal L • (⊤ : Submodule L (X ⟶ Y)) := by
  have z : constant (X := X) (Y := Y) 0 = 0 := TensorProduct.tmul_zero ..
  simpa only [h, z, sub_zero] using error_mem φ f

theorem surjective_of_reduction {W : Type*} [AddCommGroup W] [Module L W]
    [FiniteDimensional k (X.right ⟶ Y.right)] (g : W →ₗ[L] (X ⟶ Y))
    (h : ∀ f : X ⟶ Y, ∃ w, (reduce C φ).map (g w) = (reduce C φ).map f) :
    Function.Surjective g := by
  let : Module.Finite L (X ⟶ Y) :=
    Module.Finite.base_change k L (X.right ⟶ Y.right)
  apply LinearMap.range_eq_top.mp
  apply top_unique
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (Module.Finite.fg_top (R := L))
    (I := maximalIdeal L) (by rw [jacobson_eq_maximalIdeal _ bot_ne_top])
  intro f _
  obtain ⟨w, hw⟩ := h f
  refine Submodule.mem_sup.mpr ⟨g w, ⟨w, rfl⟩, f - g w, kernel_mem φ ?_, add_sub_cancel ..⟩
  rw [Functor.map_sub, hw, sub_self]

theorem isIso_of_reduce (f : X ⟶ Y) [IsIso ((reduce C φ).map f)]
    [FiniteDimensional k (X.right ⟶ X.right)] [FiniteDimensional k (Y.right ⟶ Y.right)] :
    IsIso f := by
  let F := reduce C φ
  have left : Function.Surjective (Linear.leftComp L X f) := by
    apply surjective_of_reduction φ
    intro g
    refine ⟨constant (inv (F.map f) ≫ F.map g), ?_⟩
    change F.map (f ≫ _) = F.map g
    rw [Functor.map_comp, reduce_constant, IsIso.hom_inv_id_assoc]
  have right : Function.Surjective (Linear.rightComp L Y f) := by
    apply surjective_of_reduction φ
    intro g
    refine ⟨constant (F.map g ≫ inv (F.map f)), ?_⟩
    change F.map (constant (X := Y) (Y := X) (F.map g ≫ inv (F.map f)) ≫ f) = F.map g
    rw [Functor.map_comp, reduce_constant, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨u, hu⟩ := left (𝟙 X)
  obtain ⟨v, hv⟩ := right (𝟙 Y)
  change f ≫ u = 𝟙 X at hu
  change v ≫ f = 𝟙 Y at hv
  have he : u = v := by rw [← Category.id_comp u, ← hv, Category.assoc, hu, Category.comp_id]
  exact ⟨⟨u, hu, he.symm ▸ hv⟩⟩

end CatLib.Frobenius.RingExtension
