/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 21:57:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairRestriction
public import CatLib.FusionCategory.Frobenius.PeripheralFixed
public import CatLib.FusionCategory.Frobenius.FullParabolic

/-! # Rigid integrality on three strands

The three possible coloring patterns give triangle actions. Their
parabolic constraints yield the strict rigidity inequality in all
ranks, so the reflection proof applies to every coloring.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid ColoredBraid Disk Sphere BraidPadding RankOneUpdate Constituent Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {I : Type*} {w : Fin 3 → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]

theorem integralModel_three_distinct_quasi (ρ : Representation ℂ (stabilizer w) V)
    (inj : Function.Injective w) (irr : ρ.IsIrreducible)
    (p : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    IntegralModel ρ := by
  let x := adjacentTwist w 1
  let y := adjacentTwist w 0
  have hx := adjacentTwist_mem w 1
  have hy := adjacentTwist_mem w 0
  have px : QuasiUnipotent ρ x := p x (intervalGenerators_twist w hx)
  have py : QuasiUnipotent ρ y := p y (intervalGenerators_twist w hy)
  have pp : QuasiUnipotent ρ (x*y) := quasi_product p (intervalGenerators_pair w hx hy)
  apply Reflection.integral_triangle_quasi ρ irr (Three.generate w inj) px py pp
    (p _ (show DiskTwist (Three.total w).val from .full 3)) (Three.scalar_center ρ irr)
  have zero (g : stabilizer w) : ρ.linHom ρ (g^0) = 1 := by rw [pow_zero,map_one]
  apply AffineTriangle.of_local_actions _ rig (Three.generate w inj) (zero x) (zero y)
    (zero (x*y)) (Three.adjoint_center ρ irr)
  intro X Y u v p' fx fy fp
  obtain ⟨q,qx,qy,qz,_⟩ := Three.comparison w inj 0
  obtain ⟨F,hF,kF⟩ := (Four.triangle_iff 0 X Y).mpr ⟨u,v,p'⟩
  let f := F.comp q
  have x' : f x = X := by rw [show f x = F (q (adjacentTwist w 1)) from rfl,qx,hF]
  have y' : f y = Y := by rw [show f y = F (q (adjacentTwist w 0)) from rfl,qy,kF]
  have z : f (Three.total w) = 1 := by rw [show f = F.comp q from rfl,MonoidHom.comp_apply,qz,map_one]
  refine ⟨f,x',y',z,fun g hg => Or.inr ?_⟩
  have hx' : x.val = MulAut.conj 1 (Three.a^2) := by
    change Intervals.twist (strand 3) 1 2 = _
    rw [Intervals.twist_two,map_one]; rfl
  have hy' : y.val = MulAut.conj 1 (Three.b^2) := by
    change Intervals.twist (strand 3) 0 2 = _
    rw [Intervals.twist_two,map_one]; rfl
  exact Three.fixed_disks 1 hx' hy' f z (by rwa [x']) (by rwa [y'])
    (by rwa [map_mul,x',y']) g hg

theorem integralModel_three_distinct (ρ : Representation ℂ (stabilizer w) V)
    (inj : Function.Injective w) (irr : ρ.IsIrreducible)
    (p : ∀ g ∈ twists (stabilizer w), Periodic ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    IntegralModel ρ := by
  exact integralModel_three_distinct_quasi ρ inj irr (fun g hg => (p g hg).quasiUnipotent) rig

open Three in
theorem integralModel_three_pair_quasi (ρ : Representation ℂ (stabilizer w) V)
    (rep : ¬ Function.Injective w) (diff : ¬ ∀ i j, w i = w j) (irr : ρ.IsIrreducible)
    (p : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    IntegralModel ρ := by
  obtain ⟨t,ht⟩ := choose_pair w rep
  let f := (MulAut.conj t).toMonoidHom
  have disk : DiskTwist (f (a^2)) := (three_outer ⟨1,by decide⟩).disk.conjugate t
  let x : stabilizer w := ⟨f (a^2),pure_le_stabilizer w disk.pure⟩
  let y : stabilizer w := ⟨f b,ht⟩
  have hx : x.val = MulAut.conj t (a^2) := rfl
  have hy : y.val = MulAut.conj t b := rfl
  have sq : (x*y)^2 = total w := by
    apply Subtype.ext
    change (f (a^2)*f b)^2 = fullTwist 3
    rw [← map_mul,← map_pow,central_square]
    change t * fullTwist 3 * t⁻¹ = _
    rw [← (full_central t).eq,mul_inv_cancel_right]
  have center : QuasiUnipotent ρ (total w) := p _ (show DiskTwist (total w).val from .full 3)
  have px : QuasiUnipotent ρ x := p _ disk
  have py : QuasiUnipotent ρ y := by
    apply QuasiUnipotent.root (by decide : 0 < 2)
    apply p
    change DiskTwist ((f b)^2)
    rw [← map_pow]
    exact (three_outer ⟨0,by decide⟩).disk.conjugate t
  have pt : QuasiUnipotent ρ (x*y) := QuasiUnipotent.root (by decide : 0 < 2) (by rwa [sq])
  have gen := fun K u v (_ : total w ∈ K) => pair_generate diff t hx hy K u v
  apply Reflection.integral_triangle_quasi ρ irr gen px py pt center (scalar_center ρ irr)
  have zero (g : stabilizer w) : ρ.linHom ρ (g^0) = 1 := by rw [pow_zero,map_one]
  have ct : ρ.linHom ρ ((x*y)^2) = 1 := by rw [sq]; exact adjoint_center ρ irr
  apply AffineTriangle.of_local_actions _ rig gen (zero x) (zero y) ct (adjoint_center ρ irr)
  intro X Y u v d fx fy _
  obtain ⟨F,a',b',z,_⟩ := Sheets.pair_lift diff t hx hy X Y u v d
  refine ⟨F,a',b',z,fun g hg => Or.inr ?_⟩
  have yy : (y^2).val = MulAut.conj t (b^2) := by rw [Subgroup.coe_pow,hy,map_pow]
  apply fixed_disks t hx yy F z (by rwa [a']) (by rw [map_pow,b']; exact fixed_square fy) _ g hg
  have eq : X*Y^2 = Y⁻¹*X⁻¹*Y := by
    rw [← mul_inv_rev,inv_eq_of_mul_eq_one_right (show (X*Y)*(X*Y) = 1 by rwa [← pow_two]),
      pow_two,mul_assoc]
  rw [map_mul,map_pow,a',b',eq]
  obtain ⟨s,hs⟩ := fx
  have fixed : AffineTriangle.Fixed X⁻¹ := ⟨s,by
    change X.symm s = s
    simpa only [hs] using X.symm_apply_apply s⟩
  simpa only [inv_inv] using fixed_conj fixed Y⁻¹

open Three in
theorem integralModel_three_pair (ρ : Representation ℂ (stabilizer w) V)
    (rep : ¬ Function.Injective w) (diff : ¬ ∀ i j, w i = w j) (irr : ρ.IsIrreducible)
    (p : ∀ g ∈ twists (stabilizer w), Periodic ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    IntegralModel ρ := by
  exact integralModel_three_pair_quasi ρ rep diff irr (fun g hg => (p g hg).quasiUnipotent) rig

/-- Rigid integrality for every three-strand coloring, without a determinant hypothesis. -/
theorem integralModel_three_quasi (ρ : Representation ℂ (stabilizer w) V) (irr : ρ.IsIrreducible)
    (p : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    IntegralModel ρ := by
  by_cases inj : Function.Injective w
  · exact integralModel_three_distinct_quasi ρ inj irr p rig
  by_cases same : ∀ i j, w i = w j
  · exact integralModel_three_equal_quasi ρ same irr p rig
  exact integralModel_three_pair_quasi ρ inj same irr p rig

/-- Rigid integrality for every three-strand coloring, without a determinant hypothesis. -/
theorem integralModel_three (ρ : Representation ℂ (stabilizer w) V) (irr : ρ.IsIrreducible)
    (p : ∀ g ∈ twists (stabilizer w), Periodic ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    IntegralModel ρ := by
  exact integralModel_three_quasi ρ irr (fun g hg => (p g hg).quasiUnipotent) rig

theorem integralModel_rank_three_on_three (ρ : Representation ℂ (stabilizer w) V)
    (d : finrank ℂ V = 3) (irr : ρ.IsIrreducible)
    (p : ∀ g ∈ twists (stabilizer w), Periodic ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    IntegralModel ρ := by
  by_cases inj : Function.Injective w
  · exact integralModel_three_distinct ρ inj irr p rig
  exact integralModel_rank_three_repeated ρ inj d irr p

/-- The cyclic peripheral data realize the full monodromy formulation
on three strands, including quasi-unipotent local monodromy. -/
theorem rigidIntegrality_three (w : Fin 3 → I) : RigidIntegrality (twistData w) := by
  intro U _ _ _ σ irr _ localQuasi van
  apply integralModel_three_quasi σ irr
  · intro g hg
    obtain ⟨L,hL,m⟩ := (cyclicTwists_peripheral w).transverse g hg
    exact localQuasi L hL g m
  exact (parabolic_iff_traceZero σ).mpr ((twistData_iff w _).mp van)

theorem esnaultGroechenig_iff_four : EsnaultGroechenig ↔
    ∀ {J : Type 1} {m : ℕ}, 4 ≤ m → ∀ u : Fin m → J,
      ∃ X : Compactification (stabilizer u), Peripheral u X.neighborhoods ∧ RigidFromRankThree X := by
  rw [esnaultGroechenig_iff_rank_three]
  refine ⟨fun h _ _ hm => h (by omega),?_⟩
  intro h J m hm u
  by_cases big : 4 ≤ m
  · exact h big u
  obtain rfl : m = 3 := by omega
  exact ⟨twistData u,cyclicTwists_peripheral u,(rigid_iff_rank_three u _ (cyclicTwists_peripheral u)).mp
    (rigidIntegrality_three u)⟩

end CatLib.Frobenius.External

namespace CatLib.Frobenius.Sphere
open ColoredBraid External

/-- The residual arithmetic assumption starts at four strands. -/
def RigidTracesBeyondTriple : Prop :=
  ∀ {I : Type 1} {n : ℕ}, 4 ≤ n → ∀ (w : Fin n → I)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V), 3 ≤ Module.finrank ℂ V →
    ρ.IsIrreducible →
    (Set.range fun g => LinearMap.det (ρ g)).Finite →
    (∀ g ∈ twists (stabilizer w), Periodic ρ g) →
    Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ)) → ReducedTraces ρ

theorem configuration_iff_beyond_triple :
    ConfigurationIntegrality ↔ RigidTracesBeyondTriple := by
  rw [configuration_iff_reduced]
  refine ⟨fun h _ n hn w _ _ _ _ ρ d => h (by omega : 3 ≤ n) w ρ d,?_⟩
  intro h I n hn w V _ _ _ ρ d irr det p rig
  by_cases large : 4 ≤ n
  · exact h large w ρ d irr det p rig
  obtain rfl : n = 3 := by omega
  have unip : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g := fun g hg => (p g hg).quasiUnipotent
  apply (interval_traces_iff_reduced ρ unip).mp
  apply (integralModel_iff_interval_traces ρ irr unip).mp
  exact integralModel_three ρ irr p rig

end CatLib.Frobenius.Sphere
