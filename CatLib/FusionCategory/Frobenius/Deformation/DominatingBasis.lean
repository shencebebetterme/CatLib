/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:17:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.TransportIntegrality

/-! # Integral coordinates by maximal determinant
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module IsLocalRing Filter Topology
variable {R K V I : Type} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup V] [Module K V] [Fintype I] [DecidableEq I]
    [Module R V] [IsScalarTower R K V]

/-- An integral basis of a bounded lattice can be chosen in the lattice,
even if it is defined over a smaller coefficient ring. -/
theorem dominating_basis (W : ValuationSubring K) (h : ∀ r : R, algebraMap R K r ∈ W)
    (M : Submodule R V) (f : M.FG) (e : Basis I K V) (u : ∀ i, e i ∈ M) :
    ∃ b : Basis I K V, (∀ i, b i ∈ M) ∧ ∀ v ∈ M, ∀ i, b.coord i v ∈ W := by
  obtain ⟨S,hs,a⟩ := Submodule.fg_def.mp f
  let T := S ∪ range e
  have fin : {v : I → V | ∀ i, v i ∈ T}.Finite :=
    Set.Finite.pi' fun _ => hs.union (Set.finite_range _)
  have m : (fun i => e i) ∈ fin.toFinset := fin.mem_toFinset.mpr (fun i => Or.inr ⟨i,rfl⟩)
  obtain ⟨v,hv,l⟩ := fin.toFinset.exists_max_image (fun v => W.valuation (e.det v)) ⟨_,m⟩
  have d : e.det v ≠ 0 := by
    have w : W.valuation (e.det e) ≤ W.valuation (e.det v) := l _ m
    rw [e.det_self,map_one] at w
    exact fun z => by rw [z,map_zero] at w; exact (not_le.mpr zero_lt_one) w
  obtain ⟨li,sp⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr d)
  let b := Basis.mk li sp.ge
  refine ⟨b,fun i => ?_,fun x hx i => ?_⟩
  · rw [show b i = v i from Basis.mk_apply _ _ _]
    obtain z | ⟨j,z⟩ := fin.mem_toFinset.mp hv i
    · exact a ▸ Submodule.subset_span z
    exact z ▸ u j
  rw [← a] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    have t : update v i x ∈ fin.toFinset := by
      apply fin.mem_toFinset.mpr
      intro j
      by_cases hj : j = i
      · rw [hj,update_self];exact Or.inl hx
      rw [update_of_ne hj]
      exact fin.mem_toFinset.mp hv j
    have r : e.det v * b.coord i x = e.det (update v i x) :=
      DFunLike.congr_fun (e.det_smul_mk_coord_eq_det_update li sp.ge i) x
    have k : W.valuation (e.det (update v i x)) ≤ W.valuation (e.det v) := l _ t
    rw [← r,map_mul] at k
    exact (W.valuation_le_one_iff _).mp
      ((mul_le_mul_iff_right₀ (show 0 < W.valuation (e.det v) from
        zero_lt_iff.mpr ((map_ne_zero W.valuation).mpr d))).mp (by rwa [mul_one]))
  | zero => rw [map_zero];exact W.zero_mem
  | add x y _ _ p q => rw [map_add];exact W.toSubring.add_mem p q
  | smul c x _ p =>
    rw [← algebraMap_smul K c x,map_smul,smul_eq_mul]
    exact W.toSubring.mul_mem (h c) p

end CatLib.Frobenius.Deformation
