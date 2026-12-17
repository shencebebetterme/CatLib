/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:50:48 +08:00
-/
module

public import CatLib.Modular.WZW.CharacterSupport

/-! # Extremal weight lines in a simple alcove module -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open QuantumGroup.Lusztig DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {t : DynkinType} {k : ℕ} (a : Weight t k)
local notation "X" => a.alcoveModule

/-- Weyl invariance of multiplicities carries multiplicity one to the
whole orbit of the highest weight. -/
theorem extremal_index (w : t.WeylGroup) :
    ∃! i : (X).Index, (X).p.degree i = t.dynkinCoordinates (t.onLattice w a.vector) := by
  let := a.alcoveFintype
  let d := t.dynkinCoordinates (t.onLattice w a.vector)
  let f := fun x : t.levelForm.lattice => if t.dynkinCoordinates x = d then (1 : ℂ) else 0
  have hf (i : (X).Index) :
      f (t.onLattice w (t.dynkinCoordinates.symm ((X).p.degree i))) =
        if (X).p.degree i = a.degree then 1 else 0 := by
    unfold f d vector
    refine if_congr ?_ rfl rfl
    rw [Equiv.apply_eq_iff_eq]
    refine ⟨fun e => t.dynkinCoordinates.symm.injective ?_,fun e => by rw [e];rfl⟩
    have h := congrArg (t.onLattice w⁻¹) e
    rwa [← onLattice_mul,inv_mul_cancel,onLattice_one,← onLattice_mul,inv_mul_cancel,
      onLattice_one] at h
  have e := t.sum_onLattice k (X) a.alcoveModule_integral w f
  simp_rw [hf] at e
  obtain ⟨i,hi,hu⟩ := a.top_index a.alcoveVector_highest
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj =>
    ite_eq_right (fun h => hj (hu j h))),ite_eq_left hi] at e
  simp only [f,Equiv.apply_symm_apply,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at e
  have hc : (univ.filter fun j : (X).Index => (X).p.degree j = d).card = 1 := by
    exact_mod_cast e.symm
  obtain ⟨j,hj⟩ := card_eq_one.mp hc
  have h (u : (X).Index) : (X).p.degree u = d ↔ u = j := by
    simpa using (show u ∈ univ.filter (fun x => (X).p.degree x = d) ↔ u ∈ ({j} : Finset (X).Index)
      by rw [hj])
  exact ⟨j,(h j).mpr rfl,fun u hu => (h u).mp hu⟩

theorem homogeneous_line {d : Fin t.rank → ℤ} (h : ∃! i : (X).Index, (X).p.degree i = d)
    {x y : (X).obj.V} (hx : (X).p.proj d x = x) (hy : (X).p.proj d y = y) (hn : y ≠ 0) :
    ∃ z : ℂ, x = z • y := by
  obtain ⟨i,hi,hu⟩ := h
  have van {v} (hv : (X).p.proj d v = v) (j : (X).Index) (hj : j ≠ i) :
      (X).p.basis.repr v j = 0 := by
    have e := (X).p.proj_repr d v j
    rwa [hv,ite_eq_right (fun h => hj (hu j h))] at e
  have ne : (X).p.basis.repr y i ≠ 0 := by
    intro hz
    apply hn
    apply (X).p.basis.repr.injective
    ext j
    rw [map_zero,Finsupp.zero_apply]
    by_cases hj : j = i
    · exact hj.symm ▸ hz
    exact van hy j hj
  refine ⟨(X).p.basis.repr x i / (X).p.basis.repr y i, (X).p.basis.repr.injective ?_⟩
  ext j
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul]
  by_cases hj : j = i
  · rw [hj,div_mul_cancel₀ _ ne]
  rw [van hx j hj,van hy j hj,mul_zero]

end CatLib.WZW.Weight
