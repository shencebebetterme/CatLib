/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:28:53 +08:00
-/
module

public import CatLib.Modular.WZW.RankOneSpherical
public import CatLib.Modular.WZW.CartanConjugation
public import CatLib.Modular.WZW.Longest
public import CatLib.HopfAlgebra.Quantum.CasimirTrace
public import CatLib.TensorCategory.Pivotal.Hierarchy

/-! # Sphericality of the integral weight category

The Cartan character of a weight module, with an arbitrary intertwiner
inserted, takes the same value at every point in a Weyl orbit of doubled
integral weights. For a simple reflection the perpendicular factor
commutes with the raising operator. The rank-one Casimir recurrence
then gives symmetry in the parallel factor. At the two points ±2ρ this
identifies the left and right categorical traces.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory Module QuantumGroup QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType) (k : ℕ) (X : t.WeightModules k)
local notation "L" => Fin t.rank → ℤ
local notation "D" => t.quantumDatum k

/-- Cartan phase against a fixed integral weight, acting on a graded module. -/
def phaseOperator (a : L) : Module.End ℂ X.obj.V :=
  X.p.basis.constr ℂ (fun j => t.cartanPhase k a (X.p.degree j) • X.p.basis j)

theorem phaseOperator_apply (a : L) (j : X.Index) :
    t.phaseOperator k X a (X.p.basis j) =
      t.cartanPhase k a (X.p.degree j) • X.p.basis j := by
  rw [phaseOperator, Basis.constr_basis]

theorem phaseOperator_mul (a b : L) :
    t.phaseOperator k X a * t.phaseOperator k X b = t.phaseOperator k X (a+b) := by
  apply X.p.basis.ext
  intro j
  rw [Module.End.mul_apply, phaseOperator_apply, map_smul, phaseOperator_apply,
    phaseOperator_apply, smul_smul, cartanPhase_add_left, mul_comm]

@[simp] theorem phaseOperator_zero : t.phaseOperator k X 0 = 1 := by
  apply X.p.basis.ext
  intro j
  rw [phaseOperator_apply, cartanPhase_zero_left, one_smul, Module.End.one_apply]

theorem phaseOperator_homogeneous (a b : L) (x : X.obj.V)
    (h : ∀ j, X.p.basis.repr x j ≠ 0 → X.p.degree j = b) :
    t.phaseOperator k X a x = t.cartanPhase k a b • x := by
  let := X.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ X.obj.V)
  rw [← X.p.basis.sum_repr x, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : X.p.basis.repr x j = 0
  · rw [e, zero_smul, map_zero, smul_zero]
  rw [map_smul, phaseOperator_apply, h j e, smul_comm]

theorem phaseOperator_raising (a : L) (i : Fin t.rank) :
    t.phaseOperator k X a * X.obj.ρ (dp (D) .pos i 1) =
      weight ((D).param i) (a i) • (X.obj.ρ (dp (D) .pos i 1) * t.phaseOperator k X a) := by
  apply X.p.basis.ext
  intro j
  rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, phaseOperator_apply,
    map_smul, t.phaseOperator_homogeneous k X a _ _ (X.p.shift .pos i 1 j),
    cartanPhase_add_right, t.cartanPhase_symm k a (displacement (D) .pos i 1),
    cartanPhase_displacement, pow_one, smul_smul, mul_comm]

theorem phaseOperator_signedTorus (s : Half) (i : Fin t.rank) (n : ℕ) :
    t.phaseOperator k X (displacement (D) s i n) = X.obj.ρ (t.signedTorus k s i ^ n) := by
  apply X.p.basis.ext
  intro j
  rw [phaseOperator_apply, t.signedTorus_action k (X.p.toral j)]

theorem phaseOperator_period (i : Fin t.rank) :
    t.phaseOperator k X ((2 * t.rootOrder k i : ℤ) • t.cartan i) = 1 := by
  have e : ((D).param i : ℂ) ^ (2 * t.rootOrder k i) = 1 := by
    rw [pow_mul]
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact dvd_of_eq (t.orderOf_param_sq k i)
  apply X.p.basis.ext
  intro j
  rw [phaseOperator_apply, show (2 * t.rootOrder k i : ℤ) • t.cartan i =
    displacement (D) .pos i (2 * t.rootOrder k i) by ext l; simp [displacement_pos],
    cartanPhase_displacement, weight_eq, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, e, one_zpow, one_smul, Module.End.one_apply]

/-- Torus power reflection at one root, with an insertion commuting
with the corresponding raising operator. -/
theorem trace_phaseOperator_root (i : Fin t.rank) (n : ℤ) (f : Module.End ℂ X.obj.V)
    (hf : Commute f (X.obj.ρ (dp (D) .pos i 1))) :
    LinearMap.trace ℂ X.obj.V (t.phaseOperator k X (n • t.cartan i) * f) =
      LinearMap.trace ℂ X.obj.V (t.phaseOperator k X ((-n) • t.cartan i) * f) := by
  let T (m : ℤ) := t.phaseOperator k X (m • t.cartan i)
  have hT (a b : ℤ) : T a * T b = T (a+b) := by
    simp only [T, add_smul, phaseOperator_mul]
  refine CasimirTrace.trace_reflection ((D).param i) T (X.obj.ρ (dp (D) .pos i 1))
    (X.obj.ρ (dp (D) .neg i 1)) hT ?_ ?_ (t.rootOrder k i) ?_
    (t.rootOrder_pos k i) ?_ n f hf
  · intro m
    dsimp only [T]
    rw [phaseOperator_raising, Pi.smul_apply, smul_eq_mul, cartan_diag]
  · have h : dp (D) .pos i 1 * dp (D) .neg i 1 - dp (D) .neg i 1 * dp (D) .pos i 1 =
        (D).coeff i • (t.signedTorus k .pos i - t.signedTorus k .neg i) :=
      (generator_relations (D)).comm i
    have h₁ : T 1 = X.obj.ρ (t.signedTorus k .pos i) := by
      simpa only [T, one_smul, pow_one, show displacement (D) .pos i 1 = t.cartan i by
        ext j; simp [displacement_pos]] using t.phaseOperator_signedTorus k X .pos i 1
    have h₂ : T (-1) = X.obj.ρ (t.signedTorus k .neg i) := by
      simpa only [T, neg_one_smul, pow_one, show displacement (D) .neg i 1 = -t.cartan i by
        ext j; simp [displacement_neg]] using t.phaseOperator_signedTorus k X .neg i 1
    have he : ((D).param i : ℂ) - ((D).param i : ℂ)⁻¹ ≠ 0 := sub_ne_zero.mpr (t.admissible k i)
    rw [← map_mul, ← map_mul, ← map_sub X.obj.ρ, h, map_smul, smul_smul, Datum.coeff,
      mul_inv_cancel₀ he, one_smul, map_sub, h₁, h₂]
  · intro m hm hlt h
    exact (not_le.mpr hlt) (Nat.le_of_dvd hm ((t.quantumInteger_eq_zero_iff k i m).mp h))
  · intro m
    rw [← hT, show T (2 * t.rootOrder k i) = 1 from t.phaseOperator_period k X i, mul_one]

/-- Weyl symmetry of the doubled Cartan character with an intertwiner.
The inserted map need only commute with the quantum-group action. -/
theorem trace_phaseOperator_reflect (f : X.obj ⟶ X.obj) (a : L) (i : Fin t.rank) :
    LinearMap.trace ℂ X.obj.V (t.phaseOperator k X
      ((a - a i • t.cartan i) + (a - a i • t.cartan i)) * f.hom.hom) =
    LinearMap.trace ℂ X.obj.V (t.phaseOperator k X (a+a) * f.hom.hom) := by
  let b := a+a - a i • t.cartan i
  let e := dp (D) .pos i 1
  have he : Commute (t.phaseOperator k X b) (X.obj.ρ e) := by
    have hb : b i = 0 := by
      simp only [b, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t.cartan_diag]
      ring
    rw [Commute, SemiconjBy, show e = dp (D) .pos i 1 from rfl, phaseOperator_raising,
      hb, weight_zero, one_smul]
  have hf : Commute f.hom.hom (X.obj.ρ e) := LinearMap.ext (f.comm e)
  have h := (t.trace_phaseOperator_root k X i (a i) _ (he.mul_left hf)).symm
  rw [← mul_assoc, ← mul_assoc, phaseOperator_mul, phaseOperator_mul,
    show -(a i) • t.cartan i + b = (a - a i • t.cartan i) + (a - a i • t.cartan i) by
      dsimp only [b]; rw [neg_smul]; abel,
    show a i • t.cartan i + b = a+a by dsimp only [b]; abel] at h
  exact h

theorem phaseOperator_pivot :
    t.phaseOperator k X ((fun _ => 1) + (fun _ => 1)) = X.obj.ρ (t.pivot k).val := by
  apply X.p.basis.ext
  intro j
  rw [phaseOperator_apply, t.pivot_action k (X.p.toral j), cartanPhase_add_left,
    cartanPhase, ← Complex.exp_add, pivotPhase, weylVector]
  congr 2
  ring

theorem phaseOperator_pivotInv :
    t.phaseOperator k X ((fun _ => -1) + (fun _ => -1)) = X.obj.ρ (t.pivot k).inv := by
  apply left_inv_eq_right_inv (a := X.obj.ρ (t.pivot k).val)
  · rw [← phaseOperator_pivot, phaseOperator_mul,
      show ((fun _ => -1) + (fun _ => -1) : L) + ((fun _ => 1) + (fun _ => 1)) = 0 by
        ext j; simp, phaseOperator_zero]
  · rw [← map_mul, Units.val_inv, map_one]

/-- Any representation admitting an integral weight grading has equal
pivotal traces, even on intertwiners which forget the grading. -/
theorem pivotal_traces_eq_of_weightModule (f : X.obj ⟶ X.obj) :
    (t.pivotal k).leftTrace f = (t.pivotal k).rightTrace f := by
  apply FiniteModuleRep.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  refine (t.pivotalTrace k f).trans (Eq.trans ?_ (t.pivotalRightTrace k f).symm)
  have h := t.weylVector_neg_invariance
    (fun a => LinearMap.trace ℂ X.obj.V (t.phaseOperator k X (a+a) * f.hom.hom))
    (t.trace_phaseOperator_reflect k X f)
  rw [phaseOperator_pivotInv, phaseOperator_pivot] at h
  exact h.symm

theorem pivotal_traces_eq_of_graded {Y : t.Representations k}
    (h : t.graded k Y) (f : Y ⟶ Y) :
    (t.pivotal k).leftTrace f = (t.pivotal k).rightTrace f := by
  obtain ⟨I, ⟨p⟩⟩ := h
  exact t.pivotal_traces_eq_of_weightModule k ⟨Y, I, p⟩ f

/-- Spherical pivotal trace for the category of finite integral weight
modules at every WZW parameter. -/
theorem weightPivotal_isTraceSpherical : (t.weightPivotal k).IsTraceSpherical := by
  intro X f
  exact WeightModule.hom_ext (t.pivotal_traces_eq_of_weightModule k X f.val)

theorem weightPivotal_isSpherical : (t.weightPivotal k).IsSpherical :=
  (t.weightPivotal_isTraceSpherical k).isSpherical

/-- The spherical structure with pivot `K_{2ρ}` on the given weight tensor category. -/
abbrev weightSphericalCategory : SphericalCategory (t.WeightModules k) where
  pivotal := t.weightPivotal k
  traceSpherical := t.weightPivotal_isTraceSpherical k

end CatLib.WZW.DynkinType
