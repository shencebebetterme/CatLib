/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:28:05 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TwistedDetection

/-! # Projectively faithful restriction to twisted grouplikes -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedBy
open Coalgebra HopfAlgebra Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    {A : Type*} [Ring A] [Algebra k A] (ρ : H →ₐ[k] A)

def rightAntipode : H →ₐ[k] End k A where
  toFun y := LinearMap.mulRight k (ρ (antipode k y))
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp [antipode_mul_antidistrib,mul_assoc]
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [mul_add]
  commutes' r := by
    ext x
    rw [Algebra.algebraMap_eq_smul_one,map_smul,antipode_one,map_smul,map_one]
    simp [Algebra.algebraMap_eq_smul_one]

def conjugation : H ⊗[k] H →ₐ[k] End k A :=
  Algebra.TensorProduct.lift ((Algebra.lmul k A).comp ρ) (rightAntipode ρ)
    (fun x y => LinearMap.ext fun z => (mul_assoc (ρ x) z (ρ (antipode k y))).symm)

theorem conjugation_tmul (x y : H) (z : A) :
    conjugation ρ (x ⊗ₜ[k] y) z = ρ x * z * ρ (antipode k y) := by
  rw [conjugation,Algebra.TensorProduct.lift_tmul]
  exact (mul_assoc _ _ _).symm

def adjoint : H →ₐ[k] End k A := (conjugation ρ).comp (Bialgebra.comulAlgHom k H)

theorem adjoint_nontrivial (h : ∃ g : GroupLike k H, ∃ z : A, ¬ Commute (ρ g.val) z) :
    adjoint ρ ≠ (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k H) := by
  obtain ⟨g,z,h⟩ := h
  intro e
  have t : adjoint ρ g.val = 1 := by
    rw [e,AlgHom.comp_apply]
    change algebraMap k (End k A) (counit (R := k) g.val) = _
    rw [g.isGroupLikeElem_val.counit_eq_one,map_one]
  have a := DFunLike.congr_fun t z
  change conjugation ρ (comul (R := k) g.val) z = z at a
  rw [g.isGroupLikeElem_val.comul_eq_tmul_self,conjugation_tmul] at a
  have c := congrArg (fun w => w * ρ g.val) a
  rw [mul_assoc _ (ρ _) (ρ g.val),← map_mul,g.isGroupLikeElem_val.antipode_mul_cancel,
    map_one,mul_one] at c
  exact h c

variable {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J)

theorem scalar_adjoint {g : H} (hg : letI := hopfAlgebra hJ
    IsGroupLikeElem k (show TwistedBy J from g)) {c : k} (hc : ρ g = algebraMap k A c) :
    adjoint ρ g = 1 := by
  let := hopfAlgebra hJ
  let t := antipodeUnit hJ
  have a : t.inv * antipode k g * t.val * g = 1 := by
    rw [mul_assoc t.inv (antipode k g) t.val]
    exact hg.antipode_mul_cancel
  have b : ρ (antipode k g * g) = 1 := by
    apply conjugate _ t
    rw [← map_one ρ,← a]
    simp only [map_mul,hc,mul_assoc]
    rw [Algebra.commutes]
  have d : J.inv * comul (R := k) g * J.val = g ⊗ₜ[k] g := hg.comul_eq_tmul_self
  change conjugation ρ (comul (R := k) g) = 1
  apply conjugate _ J
  rw [d]
  apply LinearMap.ext
  intro x
  rw [conjugation_tmul,End.one_apply,hc,Algebra.commutes,mul_assoc,Algebra.commutes,
    ← hc,← map_mul,b,mul_one]

theorem projective (simple : ∀ {L : Type u} [Ring L] [HopfAlgebra k L] (f : H →ₐc[k] L),
    f.toAlgHom ≠ (Algebra.ofId k L).comp (Bialgebra.counitAlgHom k H) → Function.Injective f)
    (h : ∃ g : GroupLike k H, ∃ z : A, ¬ Commute (ρ g.val) z)
    {g : H} (hg : letI := hopfAlgebra hJ
    IsGroupLikeElem k (show TwistedBy J from g)) {c : k} (hc : ρ g = algebraMap k A c) :
    g = 1 :=
  detects hJ simple _ (adjoint_nontrivial ρ h) hg (scalar_adjoint ρ hJ hg hc)

end CatLib.TwistedBy
