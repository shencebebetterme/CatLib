/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:18:43 +08:00
-/
module

public import CatLib.Modular.WZW.CharacterEvaluation
public import CatLib.Modular.WZW.ProbeRotation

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

theorem basis_grading (i : a.alcoveModule.Index) : p ((X).p.degree i) = p a.degree :=
  t.degree_invariant k a.integrableModule p (by intro b j; rw [map_add,hp,add_zero])
    _ a.alcoveVector_highest.proj a.alcoveVector_highest.ne_zero i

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
