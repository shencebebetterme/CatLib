/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:45:36 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.OrbitWeight

/-! # Dimension bounds without exactness of the two-sided action -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 690000
universe l v
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j]
    [Fintype (SimpleClass A)] [Fintype (SimpleClass C)]
local notation "P" => SimpleProjectiveCovers.choose k A
local notation "Q" => SimpleProjectiveCovers.choose k C
local notation "w" => pairWeight (k := k) i j

variable [Fintype (SimpleClass B)]
local notation "D" => SimpleProjectiveCovers.choose k B

/-- The top multiplicities count the dimension of the whole projective
cover. Equality with the dimension of the object detects projectivity. -/
theorem top_dimension (U : B) :
    let r := ∑ s : SimpleClass B, (Module.finrank k (U ⟶ s.rep) : ℝ) * fpDim k ((D).obj s)
    fpDim k U ≤ r ∧ (fpDim k U = r → Projective U) := by
  obtain ⟨V,q,hq⟩ := FiniteAbelianCategory.exists_projective_cover k U
  have := hq.epi
  have := hq.projective
  have rk (s : SimpleClass B) : Module.finrank k (U ⟶ s.rep) = Module.finrank k (V ⟶ s.rep) :=
    (LinearEquiv.ofBijective (Linear.leftComp k s.rep q)
      ⟨fun _ _ e => (cancel_epi q).mp e,fun f => hq.factors_to_simple k f⟩).finrank_eq
  have eq : (∑ s : SimpleClass B, (Module.finrank k (U ⟶ s.rep) : ℝ) * fpDim k ((D).obj s)) =
      fpDim k V := by
    simp only [rk,fpDim_eq_dimensionCharacter]
    exact QuasiTensorStructure.projective_dimension k (D) V
  dsimp only
  rw [eq]
  refine ⟨fpDim_le_of_epi k q,fun e => ?_⟩
  have := isIso_of_epi_of_fpDim_eq k q e.symm
  exact Projective.of_iso (asIso q) hq.projective

/-- The global bound with the regular weight at the tensor unit.
Equality forces every pair of indecomposable projectives to be projective. -/
theorem orbit_bound :
    globalFPDim k A * globalFPDim k C ≤ orbitDim (k := k) i j * w (𝟙_ B) ∧
    (globalFPDim k A * globalFPDim k C = orbitDim (k := k) i j * w (𝟙_ B) →
      ∀ (x : SimpleClass A) (y : SimpleClass C), Projective (i.obj ((P).obj x) ⊗ j.obj ((Q).obj y))) := by
  let U (x : SimpleClass A) (y : SimpleClass C) := i.obj ((P).obj x) ⊗ j.obj ((Q).obj y)
  let a (x : SimpleClass A) (y : SimpleClass C) := fpDim k x.rep * fpDim k y.rep
  let r (x : SimpleClass A) (y : SimpleClass C) := ∑ s : SimpleClass B,
    (Module.finrank k (U x y ⟶ s.rep) : ℝ) * fpDim k ((D).obj s)
  have d₁ : globalFPDim k A * globalFPDim k C = ∑ x, ∑ y, a x y * fpDim k (U x y) := by
    rw [globalFPDim_eq_sum,globalFPDim_eq_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold a U
    rw [fpDim_tensor,(IsTensorFunctor.toQuasiTensorStructure k i).finiteFPDim_map k,
      (IsTensorFunctor.toQuasiTensorStructure k j).finiteFPDim_map k]
    ring
  have d₂ : orbitDim (k := k) i j * w (𝟙_ B) = ∑ x, ∑ y, a x y * r x y := by
    have eq : orbitDim (k := k) i j * w (𝟙_ B) =
        ∑ s : SimpleClass B, w s.rep * fpDim k ((D).obj s) := by
      rw [orbitDim,Finset.sum_mul,Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      split
      · rename_i z
        rw [orbit_weight z]
        ring
      · rename_i z
        rw [pairWeight_outside z,zero_mul]
    rw [eq]
    unfold pairWeight
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold a r U
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  have pos (x y) : 0 < a x y := mul_pos (fpDim_of_nonzero k (Simple.not_isZero _))
    (fpDim_of_nonzero k (Simple.not_isZero _))
  have le (x y) : a x y * fpDim k (U x y) ≤ a x y * r x y :=
    mul_le_mul_of_nonneg_left (top_dimension (k:=k) (U x y)).1 (pos x y).le
  rw [d₁,d₂]
  have row (x) := Finset.sum_le_sum (s := Finset.univ) fun y _ => le x y
  refine ⟨Finset.sum_le_sum fun x _ => row x,fun eq x y => ?_⟩
  have ex := (Finset.sum_eq_sum_iff_of_le (fun x _ => row x)).mp eq x (Finset.mem_univ _)
  have ey := (Finset.sum_eq_sum_iff_of_le (fun y _ => le x y)).mp ex y (Finset.mem_univ _)
  exact (top_dimension (k:=k) (U x y)).2 (mul_left_cancel₀ (pos x y).ne' ey)

end CatLib.FiniteFactorization
