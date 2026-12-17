/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:28:45 +08:00
-/
module

public import CatLib.Modular.WZW.CharacterGrading

/-! # Dominance bounds on the character expansion

Any integral functional nonnegative on the simple roots bounds the
weights in the simple and the labels in its Weyl expansion. The same
bound on a Weyl translate of the Weyl vector follows by realizing it at
an auxiliary level large enough to contain the Weyl vector.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open QuantumGroup QuantumGroup.Lusztig WeightModule
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {t : DynkinType} {k : ℕ}
  (p : (Fin t.rank → ℤ) →+ ℤ) (hp : ∀ i, 0 ≤ p (t.cartan i)) (a : Weight t k)
local notation "D" => t.quantumDatum k
local notation "X" => a.alcoveModule
include hp

private theorem proj_above {f : t.restricted k} (hf : f ∈ rootPart (D) .neg)
    (b : Fin t.rank → ℤ) (hb : p a.degree < p b) :
    (X).p.proj b ((X).obj.ρ f a.alcoveVector) = 0 := by
  revert b
  refine rootPart_induction (D) .neg (P := fun g => ∀ b, p a.degree < p b →
    (X).p.proj b ((X).obj.ρ g a.alcoveVector) = 0) hf ?_ ?_ ?_ ?_
  · intro b hb
    rw [map_one, Module.End.one_apply]
    have e := (X).p.projectors.apply_of_mem (b := a.degree) ⟨_,a.alcoveVector_highest.proj⟩ b
    rw [ite_eq_right (fun h => hb.ne (congrArg p h))] at e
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
    rw [e, sub_neg_eq_add, map_add, map_nsmul]
    exact hb.trans_le (le_add_of_nonneg_right (nsmul_nonneg (hp i) n))

theorem basis_bound (i : a.alcoveModule.Index) : p ((X).p.degree i) ≤ p a.degree := by
  by_contra! hn
  obtain ⟨r,hr⟩ := (X).cyclic a.alcoveVector_highest.proj a.alcoveVector_highest.ne_zero
    ((X).p.basis i)
  obtain ⟨f,hf,e⟩ := a.negative_action a.alcoveVector_highest.toBoundedHighest r
  have h := a.proj_above p hp hf _ hn
  rw [e, hr, WeightBasis.proj_basis, ite_eq_left rfl] at h
  exact (X).p.basis.ne_zero i h

theorem vector_bound (w : t.WeylGroup) :
    p (t.dynkinCoordinates (t.onLattice w a.vector)) ≤ p a.degree := by
  obtain ⟨e,he⟩ := t.onLattice_word_exists k (X) a.alcoveModule_integral w
  obtain ⟨i,hi,_⟩ := a.top_index a.alcoveVector_highest
  obtain ⟨j,hj⟩ := DynkinType.degree_of_proj a.integrableModule (he i)
    ((map_ne_zero_iff e e.injective).mpr ((X).p.basis.ne_zero i))
  dsimp only at hj
  rw [hi] at hj
  exact (congrArg p hj.symm).le.trans (a.basis_bound p hp j)

theorem weylVector_bound (w : t.WeylGroup) :
    p (t.dynkinCoordinates (t.onLattice w t.weylVector)) ≤ p (t.dynkinCoordinates t.weylVector) := by
  let b : Weight t (t.level (fun _ => 1)) := ⟨fun _ => 1,le_rfl⟩
  have e : b.degree = t.dynkinCoordinates t.weylVector := by
    rw [t.coordinates_rho]
    ext i
    exact Int.ofNat_one
  have he : b.vector = t.weylVector := (congrArg t.dynkinCoordinates.symm e).trans
    (t.dynkinCoordinates.symm_apply_apply _)
  simpa only [he,e] using b.vector_bound p hp w

/-- Dominance in the Weyl expansion, tested against one nonnegative functional. -/
theorem characterCoefficient_bound (b : Weight t k) (h : a.characterCoefficient b ≠ 0) :
    p b.degree ≤ p a.degree := by
  let := a.alcoveFintype
  rw [a.characterCoefficient_eq, Finsupp.finsetSum_apply] at h
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [shifted_vacuum, DynkinType.translatedSum, Finsupp.finsetSum_apply] at hi
  obtain ⟨w,_,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have e : b.shifted = t.dynkinCoordinates.symm ((X).p.degree i) + t.onLattice w t.weylVector :=
    Classical.byContradiction fun he => hw (Finsupp.single_eq_of_ne he)
  have eq := congrArg (fun z => p (t.dynkinCoordinates z)) e
  rw [shifted_eq, vector, t.coordinates_add, t.coordinates_add, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, map_add, map_add] at eq
  exact le_of_add_le_add_right (eq.le.trans
    (add_le_add (a.basis_bound p hp i) (weylVector_bound (t := t) p hp w)))

end CatLib.WZW.Weight
