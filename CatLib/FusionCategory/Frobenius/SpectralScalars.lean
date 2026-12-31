/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:33:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WeightedWords
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Scalar functions on generalized eigenspaces -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Spectrum

variable {V W E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup E] [Module ℂ E] {S : End ℂ V} {T : End ℂ W} {R : End ℂ E}
    {a b : ℂ} {x : V} {y : W}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ E]

open DirectSum

theorem decomposition (S : End ℂ V) : DirectSum.IsInternal S.maxGenEigenspace :=
  isInternal_submodule_of_iSupIndep_of_iSup_eq_top S.independent_maxGenEigenspace
    S.iSup_maxGenEigenspace_eq_top

/-- On a generalized eigenspace of weight `a`, act by the scalar `p a`.
The nilpotent part does not enter this definition. -/
def grade (p : ℂ → ℂ) (S : End ℂ V) : End ℂ V :=
  (toModule ℂ ℂ V (fun a => p a • (S.maxGenEigenspace a).subtype)).comp
    (LinearEquiv.ofBijective (coeLinearMap S.maxGenEigenspace) (decomposition S)).symm.toLinearMap

theorem grade_apply (p : ℂ → ℂ) (h : x ∈ S.maxGenEigenspace a) :
    grade p S x = p a • x := by
  let z := lof ℂ ℂ (fun i => S.maxGenEigenspace i) a ⟨x,h⟩
  have hz : (LinearEquiv.ofBijective (coeLinearMap S.maxGenEigenspace)
      (decomposition S)).symm x = z := by
    rw [LinearEquiv.symm_apply_eq]
    exact (coeLinearMap_lof S.maxGenEigenspace a ⟨x,h⟩).symm
  rw [grade,LinearMap.comp_apply,LinearEquiv.coe_coe,hz]
  unfold z
  rw [toModule_lof]
  rfl

theorem cases (S : End ℂ V) (P : V → Prop) (h : ∀ a x, x ∈ S.maxGenEigenspace a → P x)
    (z : P 0) (add : ∀ x y, P x → P y → P (x+y)) (v : V) : P v :=
  Submodule.iSup_induction (motive := P) S.maxGenEigenspace
    (by rw [S.iSup_maxGenEigenspace_eq_top]; trivial : v ∈ ⨆ a, S.maxGenEigenspace a)
    h z add

theorem natural (p : ℂ → ℂ) (L : V →ₗ[ℂ] W) (h : ∀ v, T (L v) = L (S v)) (v : V) :
    grade p T (L v) = L (grade p S v) := by
  refine cases S (fun v => grade p T (L v) = L (grade p S v)) ?_ (by simp) (fun x y hx hy => by rw [map_add,map_add,hx,hy,map_add,map_add]) v
  intro a x hx
  have m : L x ∈ T.maxGenEigenspace a :=
    End.mapsTo_genEigenspace_of_comp L (LinearMap.ext h) a ⊤ hx
  rw [grade_apply p m,grade_apply p hx,map_smul]

theorem commute (p : ℂ → ℂ) {U : End ℂ V} (c : Commute S U) : Commute (grade p S) U :=
  LinearMap.ext (natural p U fun v => DFunLike.congr_fun c.eq v)

theorem value (h : x ∈ S.maxGenEigenspace a) (ne : x ≠ 0) : S.HasEigenvalue a := by
  apply End.hasEigenvalue_of_hasGenEigenvalue (k := S.maxGenEigenspaceIndex a)
  rw [End.hasGenEigenvalue_iff,← End.maxGenEigenspace_eq]
  exact fun e => ne (show x ∈ (⊥ : Submodule ℂ V) from e ▸ h)

theorem root : S.HasEigenvalue a ↔ a ∈ S.charpoly.roots := by
  rw [End.hasEigenvalue_iff_isRoot_charpoly,Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero]

theorem grade_eq (p : ℂ → ℂ) (c : ℂ) :
    grade p S = c • 1 ↔ ∀ a : ℂ, S.HasEigenvalue a → p a = c := by
  constructor
  · intro e a ha
    obtain ⟨v,hv,nv⟩ := ha.exists_hasEigenvector
    apply smul_left_injective ℂ nv
    change p a • v = c • v
    rw [← grade_apply p (End.eigenspace_le_maxGenEigenspace hv),e]
    rfl
  intro e
  apply LinearMap.ext
  refine cases S (fun v => grade p S v = (c • (1 : End ℂ V)) v) ?_ (by simp)
    (fun x y hx hy => by rw [map_add,map_add,hx,hy])
  intro a x h
  by_cases n : x = 0
  · simp [n]
  rw [grade_apply p h,e a (value h n)]
  rfl

end Spectrum

end CatLib.Frobenius.Growth
