/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:03:26 +08:00
-/
module

public import CatLib.HopfAlgebra.AssociatedGraded.CoradicalBound
public import CatLib.HopfAlgebra.PointedDual
public import CatLib.HopfAlgebra.SkewPrimitiveNaturality

/-! # Pointedness passes to the associated graded coalgebra

Projection to degree zero maps the graded coalgebra into the original one.
On a simple graded-coalgebra comodule, every functional acts through that
projection since the difference belongs to the Jacobson radical. Thus its
corestriction remains simple.
-/

@[expose] public section
noncomputable section
namespace CatLib.SplitGrading
open WithConv Coalgebra TensorProduct DirectSum finiteRational
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k C V : Type*} [Field k] [AddCommGroup C] [Module k C]
  [AddCommGroup V] [Module k V] (p : SplitGrading k C)

theorem proj_homogeneous (q : SplitGrading k V) {f : C →ₗ[k] V} (hf : p.Homogeneous q f)
    (i : ℕ) (x : C) : q.proj i (f x) = f (p.proj i x) := by
  induction x using Decomposition.inductionOn p.part with
  | zero => simp
  | add _ _ a b => simp [a, b]
  | homogeneous x =>
    rename_i j
    by_cases h : j = i
    · subst j; rw [q.proj_same (hf _ _ x.property), p.proj_same x.property]
    · rw [q.proj_ne (hf _ _ x.property) h, p.proj_ne x.property h, map_zero]

variable [Coalgebra k C] [p.IsFilteredCoalgebra]

/-- The coalgebra map back to the original coalgebra kills all positive degrees. -/
def gradeZero : p.Graded →ₗc[k] C where
  toLinearMap := p.proj 0
  counit_comp := by
    refine LinearMap.ext fun x => ?_
    change counit (R := k) (p.proj 0 x) = p.augmentation x
    have h := p.proj_homogeneous _ (p.gr_homogeneous (scalar k) (counit (R := k))) 0 x
    rw [proj_same _ (n := 0) (by simp)] at h
    exact (p.augmentation_of_zero (p.proj_mem 0 x)).symm.trans h.symm
  map_comp_comul := by
    refine LinearMap.ext fun x => ?_
    change TensorProduct.map (p.proj 0) (p.proj 0) (p.coproduct x) = comul (p.proj 0 x)
    have h := p.proj_homogeneous _ (p.gr_homogeneous (p.tensor p) (comul (R := k))) 0 x
    rw [tensor_proj, tensorProj, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h
    exact h.trans (p.coproduct_of_zero (p.proj_mem 0 x))

/-- On a simple comodule, precomposition with the degree-zero projection
does not change how a functional acts. -/
theorem contract_gradeZero [Nontrivial V] (ρ : RightCoaction k p.Graded V)
    (hs : ∀ W : Submodule k V, ρ.IsStable k W → W = ⊥ ∨ W = ⊤)
    (a : p.Graded →ₗ[k] k) (x : V) :
    contract V a (ρ.coact x) =
    contract V (show C →ₗ[k] k from a) ((ρ.corestrict p.gradeZero).coact x) := by
  let := ρ.dualModule
  have := ρ.isSimpleModule_of_stable hs
  let b : p.Graded →ₗ[k] k := (show C →ₗ[k] k from a) ∘ₗ p.gradeZero.toLinearMap
  have hj : (toConv a - toConv b : WithConv (p.Graded →ₗ[k] k)) ∈
      Ring.jacobson (WithConv (p.Graded →ₗ[k] k)) := by
    apply p.onGraded.mem_jacobson_of_vanishes
    intro y hy
    change a y - a (p.proj 0 y) = 0
    rw [p.proj_same hy, sub_self]
  have he := Module.mem_annihilator.mp
    (IsSemisimpleModule.jacobson_le_annihilator _ V hj) x
  rw [sub_smul, sub_eq_zero] at he
  change contract V a (ρ.coact x) = contract V b (ρ.coact x) at he
  rw [he]
  change _ = contract V (show C →ₗ[k] k from a) (p.gradeZero.toLinearMap.lTensor V (ρ.coact x))
  generalize ρ.coact x = t
  induction t using TensorProduct.inductionOn with
  | add _ _ u v => simp only [map_add, u, v]
  | tmul y c => rw [contract_tmul, LinearMap.lTensor_tmul, contract_tmul]; rfl

theorem graded_pointed (pt : IsPointedCoalgebra k C) : IsPointedCoalgebra k p.Graded := by
  intro n ρ hn hs
  have : NeZero n := ⟨hn⟩
  apply pt n (ρ.corestrict p.gradeZero) hn
  intro W hW
  apply hs
  rw [RightCoaction.isStable_iff_contract] at hW ⊢
  intro x hx a
  rw [p.contract_gradeZero ρ hs a x]
  exact hW x hx _

end CatLib.SplitGrading
