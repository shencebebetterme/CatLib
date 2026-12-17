/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:33:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AllDegreeInsertion
public import CatLib.FusionCategory.Frobenius.ColorChains

/-! # Color dilation on the ordinary Hochschild complex

The action in each degree is the tensor power of the dilation on unit
morphisms. Equivariance and injectivity of insertion give compatibility
with the ordinary Hochschild differential.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid.Dilation
open CategoryTheory MonoidalCategory Limits HomologicalComplex Hochschild Hochschild.Bar
open scoped IndTensor TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {I : Type}

/-- On an algebraic tensor product the simultaneous weights add. -/
theorem spans_tensorProduct {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (T : I → Module.End ℂ M) (U : I → Module.End ℂ N)
    (hT : Spans T) (hU : Spans U) :
    Spans (fun i => TensorProduct.map (T i) (U i)) := by
  refine top_unique ?_
  intro z hz
  clear hz
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy
  | tmul x y =>
    obtain ⟨s,hs⟩ := sum_project T hT x
    obtain ⟨t,ht⟩ := sum_project U hU y
    rw [← hs, ← ht, TensorProduct.sum_tmul]
    apply Submodule.sum_mem
    intro c _
    rw [TensorProduct.tmul_sum]
    apply Submodule.sum_mem
    intro d _
    apply (le_iSup _ (c+d) : space _ (c+d) ≤ _)
    intro i
    rw [TensorProduct.map_tmul, (mem_space T).mp (project_mem T hT c x) i,
      (mem_space U).mp (project_mem U hU d y) i, TensorProduct.smul_tmul_smul,
      Pi.add_apply, pow_add]

section
variable {A K : ChainComplex (ModuleCat ℂ) ℕ} (j : A ⟶ K)
    (hj : ∀ n, Function.Injective (j.f n).hom) (g : K ⟶ K)
    (u : ∀ n, Module.End ℂ (A.X n))
    (hu : ∀ n x, j.f n (u n x) = g.f n (j.f n x))

def restrictChains : A ⟶ A where
  f n := ModuleCat.ofHom (u n)
  comm' n m _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply hj m
    change j.f m (A.d n m (u n x)) = j.f m (u m (A.d n m x))
    rw [hu, ← ModuleCat.comp_apply, ← j.comm, ModuleCat.comp_apply,
      hu, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply (A.d n m) (j.f m),
      ← j.comm, ModuleCat.comp_apply (j.f n) (K.d n m), g.comm, ModuleCat.comp_apply]

theorem restrictChains_homology (n : ℕ) (z : A.homology n) :
    (homologyMap j n).hom ((homologyMap (restrictChains j hj g u hu) n).hom z) =
      (homologyMap g n).hom ((homologyMap j n).hom z) := by
  have h : restrictChains j hj g u hu ≫ j = j ≫ g := by
    apply HomologicalComplex.hom_ext
    intro m
    exact ModuleCat.hom_ext (LinearMap.ext (hu m))
  change homologyMap j n (homologyMap (restrictChains j hj g u hu) n z) =
    homologyMap g n (homologyMap j n z)
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← homologyMap_comp,
    ← homologyMap_comp, h]

end

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (B : Ind C) [MonObj B] (f : B ⟶ B)
local notation "R" => (𝟙_ (Ind C) ⟶ B)
local notation "W" => ordinaryChains B

/-- Apply the given map on each factor. -/
def tensorAction : (n : ℕ) → Module.End ℂ (W n)
  | 0 => Linear.rightComp ℂ (𝟙_ (Ind C)) f
  | n+1 => TensorProduct.map (tensorAction n) (Linear.rightComp ℂ (𝟙_ (Ind C)) f)

theorem insert_tensorAction (n : ℕ) (x : W n) :
    insertChains B n (tensorAction B f n x) = insertChains B n x ≫ mapWord f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change W n ⊗[ℂ] R at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Preadditive.add_comp]
    | tmul x a =>
      change insertChains B (n+1) (tensorAction B f n x ⊗ₜ[ℂ] (a ≫ f)) = _
      rw [insertChains_tmul, insertChains_tmul, ih, mapWord_succ,
        MonoidalCategory.tensorHom_def, pair_left_assoc, pair_right]

omit [MonObj B] in
theorem spans_tensorAction (g : I → (B ⟶ B))
    (h : Spans (fun i => Linear.rightComp ℂ (𝟙_ (Ind C)) (g i))) (n : ℕ) :
    Spans (fun i => tensorAction B (g i) n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact spans_tensorProduct (fun i => tensorAction B (g i) n) _ ih h

end CatLib.Frobenius.ColoredBraid.Dilation
