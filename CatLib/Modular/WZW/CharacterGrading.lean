/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:18:43 +08:00
-/
module

public import CatLib.Modular.WZW.CharacterEvaluation

/-! # Root-lattice grading of the character expansion

Every character coefficient preserves any additive grading of the
weight lattice that kills the simple roots.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open QuantumGroup QuantumGroup.Lusztig WeightModule WeightModule.Weyl
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {t : DynkinType} {k : ℕ} {G : Type} [AddCommGroup G]
  (p : (Fin t.rank → ℤ) →+ G) (hp : ∀ i, p (t.cartan i) = 0)
local notation "D" => t.quantumDatum k
include hp

theorem DynkinType.grading_onLattice (w : t.WeylGroup) (x : t.levelForm.lattice) :
    p (t.dynkinCoordinates (t.onLattice w x)) = p (t.dynkinCoordinates x) := by
  let := Fintype.ofFinite (t.realisation ℝ).idx
  obtain ⟨w,rfl⟩ := t.weylEquiv.surjective w
  obtain ⟨l,rfl⟩ := LieTheory.WeylWord.exists_word (t.base ℝ) w
  rw [← t.wordEval_unmap, t.onLattice_word 0]
  generalize l.map (t.simpleIndex ℝ).symm = u
  induction u with
  | nil => rfl
  | cons i u ih =>
    let y := Weyl.degree (t.quantumDatum 0) u (t.dynkinCoordinates x)
    change p (y - y i • t.cartan i) = _
    rw [map_sub, map_zsmul, hp i, smul_zero, sub_zero]
    exact ih

namespace Weight
variable (a : Weight t k)
local notation "X" => a.alcoveModule

private theorem proj_grading {f : t.restricted k} (hf : f ∈ rootPart (D) .neg) (b : Fin t.rank → ℤ)
    (hb : p a.degree ≠ p b) :
    (X).p.proj b ((X).obj.ρ f a.alcoveVector) = 0 := by
  revert b
  refine rootPart_induction (D) .neg (P := fun g => ∀ b, p a.degree ≠ p b →
    (X).p.proj b ((X).obj.ρ g a.alcoveVector) = 0) hf ?_ ?_ ?_ ?_
  · intro b hb
    rw [map_one, Module.End.one_apply]
    have e := (X).p.projectors.apply_of_mem (b := a.degree) ⟨_,a.alcoveVector_highest.proj⟩ b
    rw [ite_eq_right (fun h => hb (congrArg p h))] at e
    exact e
  · intro r g ih b hb
    rw [map_smul, LinearMap.smul_apply, map_smul, ih b hb, smul_zero]
  · intro f g ih ig b hb
    rw [map_add, LinearMap.add_apply, map_add, ih b hb, ig b hb, add_zero]
  · intro i n f ih b hb
    rw [map_mul, Module.End.mul_apply, WeightModule.proj_dp, ih, map_zero]
    have e : displacement (D) .neg i n = -(n • t.cartan i) := by
      ext j
      simp [DynkinType.displacement_neg]
    rwa [e, sub_neg_eq_add, map_add, map_nsmul, hp, smul_zero, add_zero]

theorem basis_grading (i : a.alcoveModule.Index) : p ((X).p.degree i) = p a.degree := by
  by_contra hn
  obtain ⟨r,hr⟩ := (X).cyclic a.alcoveVector_highest.proj a.alcoveVector_highest.ne_zero
    ((X).p.basis i)
  obtain ⟨f,hf,e⟩ := a.negative_action a.alcoveVector_highest.toBoundedHighest r
  have h := a.proj_grading p hp hf _ (Ne.symm hn)
  rw [e, hr, WeightBasis.proj_basis, ite_eq_left rfl] at h
  exact (X).p.basis.ne_zero i h

theorem characterCoefficient_grading (b : Weight t k) (h : p a.degree ≠ p b.degree) :
    a.characterCoefficient b = 0 := by
  let := a.alcoveFintype
  rw [a.characterCoefficient_eq, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [shifted_vacuum, DynkinType.translatedSum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun w _ => Finsupp.single_eq_of_ne ?_
  intro e
  change b.shifted = t.dynkinCoordinates.symm ((X).p.degree i) + t.onLattice w t.weylVector at e
  have eq := congrArg (fun z => p (t.dynkinCoordinates z)) e
  rw [shifted_eq, vector, t.coordinates_add, t.coordinates_add, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, map_add, map_add, DynkinType.grading_onLattice (t := t) p hp,
    a.basis_grading p hp] at eq
  exact h (add_right_cancel eq.symm)

end Weight
end CatLib.WZW
