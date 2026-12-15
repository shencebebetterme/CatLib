module

public import CatLib.FusionCategory.Frobenius.PairRestriction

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

theorem integralModel_three_distinct (ρ : Representation ℂ (stabilizer w) V)
    (inj : Function.Injective w) (irr : ρ.IsIrreducible)
    (p : ∀ g ∈ twists (stabilizer w), Periodic ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    IntegralModel ρ := by
  let x := adjacentTwist w 1
  let y := adjacentTwist w 0
  have hx := adjacentTwist_mem w 1
  have hy := adjacentTwist_mem w 0
  have px : Periodic ρ x := p x (intervalGenerators_twist w hx)
  have py : Periodic ρ y := p y (intervalGenerators_twist w hy)
  have pp : Periodic ρ (x*y) := periodic_product p (intervalGenerators_pair w hx hy)
  apply Reflection.integral_triangle ρ irr (Three.generate w inj) px py pp
    (p _ (show DiskTwist (Three.total w).val from .full 3)) (Three.scalar_center ρ irr)
  obtain ⟨i,hi,e⟩ := px
  obtain ⟨j,hj,f⟩ := py
  obtain ⟨k,hk,g⟩ := pp
  let r := i*(j*k)
  have hr : 0 < r := Nat.mul_pos hi (Nat.mul_pos hj hk)
  obtain ⟨q,qx,qy,qz,localOrder⟩ := Three.comparison w inj r
  have b : ρ.linHom ρ (y^r) = 1 := by
    rw [show r = j*(i*k) by unfold r; ac_rfl]
    exact Three.adjoint_period f _
  have c : ρ.linHom ρ ((x*y)^r) = 1 := by
    rw [show r = k*(i*j) by unfold r; ac_rfl]
    exact Three.adjoint_period g _
  exact AffineTriangle.constraint _ rig (Three.generate w inj) hr
    (Three.adjoint_period e _) b c (Three.adjoint_center ρ irr) q qx qy qz localOrder

open Three in
theorem integralModel_three_pair (ρ : Representation ℂ (stabilizer w) V)
    (rep : ¬ Function.Injective w) (diff : ¬ ∀ i j, w i = w j) (irr : ρ.IsIrreducible)
    (p : ∀ g ∈ twists (stabilizer w), Periodic ρ g)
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
  have center : Periodic ρ (total w) := p _ (show DiskTwist (total w).val from .full 3)
  have px : Periodic ρ x := p _ disk
  have py : Periodic ρ y := by
    apply Periodic.root (by decide : 0 < 2)
    apply p
    change DiskTwist ((f b)^2)
    rw [← map_pow]
    exact (three_outer ⟨0,by decide⟩).disk.conjugate t
  have pt : Periodic ρ (x*y) := Periodic.root (by decide : 0 < 2) (by rwa [sq])
  have gen := fun K u v (_ : total w ∈ K) => pair_generate diff t hx hy K u v
  apply Reflection.integral_triangle ρ irr gen px py pt center (scalar_center ρ irr)
  obtain ⟨i,hi,e⟩ := px
  obtain ⟨j,hj,g⟩ := py
  have cy : ρ.linHom ρ (y^(i*j)) = 1 := by rw [mul_comm]; exact adjoint_period g _
  have ct : ρ.linHom ρ ((x*y)^2) = 1 := by rw [sq]; exact adjoint_center ρ irr
  exact AffineTriangle.of_presentation _ rig gen (adjoint_period e j) cy ct (adjoint_center ρ irr)
    (Sheets.pair_action diff t hx hy (Nat.mul_pos hi hj))

/-- Rigid integrality for every three-strand coloring, without a determinant hypothesis. -/
theorem integralModel_three (ρ : Representation ℂ (stabilizer w) V) (irr : ρ.IsIrreducible)
    (p : ∀ g ∈ twists (stabilizer w), Periodic ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    IntegralModel ρ := by
  by_cases inj : Function.Injective w
  · exact integralModel_three_distinct ρ inj irr p rig
  by_cases same : ∀ i j, w i = w j
  · exact integralModel_three_equal ρ same irr p rig
  exact integralModel_three_pair ρ inj same irr p rig

theorem integralModel_rank_three_on_three (ρ : Representation ℂ (stabilizer w) V)
    (d : finrank ℂ V = 3) (irr : ρ.IsIrreducible)
    (p : ∀ g ∈ twists (stabilizer w), Periodic ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    IntegralModel ρ := by
  by_cases inj : Function.Injective w
  · exact integralModel_three_distinct ρ inj irr p rig
  exact integralModel_rank_three_repeated ρ inj d irr p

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
