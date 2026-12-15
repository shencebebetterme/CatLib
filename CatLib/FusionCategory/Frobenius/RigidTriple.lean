module

public import CatLib.FusionCategory.Frobenius.ThreeComparison
public import CatLib.FusionCategory.Frobenius.TriangleDimension

/-! # Rigid integrality on three strands in rank three

Repeated colors give a projective involution. With three distinct
colors the parabolic condition forces a repeated eigenvalue in the
triangle triple. In either case the two-generator trace calculation
produces an integral model.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid ColoredBraid Disk Sphere BraidPadding RankOneUpdate Constituent Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {I : Type*} {w : Fin 3 → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
private theorem adjoint_period {G : Type} [Group G] {ρ : Representation ℂ G V}
    {g : G} {r : ℕ} (h : ρ (g^r) = 1) (m : ℕ) : ρ.linHom ρ (g^(r*m)) = 1 := by
  have e : ρ (g^(r*m)) = 1 := by rw [pow_mul,map_pow,h,one_pow]
  have inv : ρ (g^(r*m))⁻¹ = 1 := by
    rw [← mul_one (ρ _),← e,← map_mul,inv_mul_cancel,map_one,e]
  apply LinearMap.ext
  intro T
  change ρ (g^(r*m)) * (T * ρ (g^(r*m))⁻¹) = T
  rw [e,inv,one_mul,mul_one]

private theorem adjoint_center (ρ : Representation ℂ (stabilizer w) V) (irr : ρ.IsIrreducible) :
    ρ.linHom ρ (Three.total w) = 1 := by
  let z := Three.total w
  have comm (g : stabilizer w) : Commute z g := Subtype.ext (full_central g.val).eq
  let T : Representation.IntertwiningMap ρ ρ := ⟨ρ z,fun g => ((comm g).map ρ).eq⟩
  obtain ⟨a,ha⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).surjective T
  have eq : ρ z = a • 1 := (congrArg Representation.IntertwiningMap.toLinearMap ha).symm
  apply LinearMap.ext
  intro U
  change ρ z * (U * ρ z⁻¹) = U
  have e : ρ z * U = U * ρ z := by rw [eq,smul_mul_assoc,one_mul,mul_smul_comm,mul_one]
  rw [← mul_assoc,e,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

private theorem integral_of_product (ρ : Representation ℂ (stabilizer w) V)
    (irr : ρ.IsIrreducible) (p : ∀ g ∈ twists (stabilizer w), Periodic ρ g)
    (hx : Periodic ρ (adjacentTwist w 1)) (hy : Periodic ρ (adjacentTwist w 0))
    (prod : Periodic ρ (adjacentTwist w 1 * adjacentTwist w 0))
    (refl : ScalarPlusRankOne (ρ (adjacentTwist w 1 * adjacentTwist w 0))) :
    IntegralModel ρ := by
  let x := adjacentTwist w 1
  let y := adjacentTwist w 0
  let K := Subgroup.closure ({x⁻¹,x*y} : Set (stabilizer w))
  have py : Periodic ρ (x⁻¹ * (x*y)) := by rw [inv_mul_cancel_left]; exact hy
  have int : IntegralCharacter (ρ.comp K.subtype) := by
    apply integral_on_closure
    · rintro _ (rfl|rfl)
      · exact hx.inv.quasiUnipotent
      · exact prod.quasiUnipotent
    exact fun l hl => trace_pair ρ hx.inv refl py.quasiUnipotent l hl
  have q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g := fun g hg => (p g hg).quasiUnipotent
  apply (integralModel_iff_interval_traces ρ irr q).mpr
  apply (interval_traces_iff_reduced ρ q).mpr
  intro l _ _ gen h
  have mem : l.prod ∈ K := by
    apply K.list_prod_mem
    intro a ha
    obtain ⟨b,hb,nc⟩ := h.1 a ha
    have hi : x⁻¹ ∈ K := Subgroup.subset_closure (.inl rfl)
    rcases adjacent_of_noncommuting w (gen a ha) (gen b hb) nc with rfl|rfl
    · change y ∈ K
      exact inv_mul_cancel_left x y ▸ K.mul_mem hi (show x*y ∈ K from Subgroup.subset_closure (.inr rfl))
    change x ∈ K
    exact inv_inv x ▸ K.inv_mem hi
  exact int ⟨_,mem⟩

theorem integralModel_rank_three_on_three (ρ : Representation ℂ (stabilizer w) V)
    (d : finrank ℂ V = 3) (irr : ρ.IsIrreducible)
    (p : ∀ g ∈ twists (stabilizer w), Periodic ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    IntegralModel ρ := by
  by_cases inj : Function.Injective w
  case neg => exact integralModel_rank_three_repeated ρ inj d irr p
  let x := adjacentTwist w 1
  let y := adjacentTwist w 0
  have hx := adjacentTwist_mem w 1
  have hy := adjacentTwist_mem w 0
  have px : Periodic ρ x := p x (intervalGenerators_twist w hx)
  have py : Periodic ρ y := p y (intervalGenerators_twist w hy)
  have pp : Periodic ρ (x*y) := periodic_product p (intervalGenerators_pair w hx hy)
  have triple : ScalarPlusRankOne (ρ x) ∨ ScalarPlusRankOne (ρ y) ∨
      ScalarPlusRankOne (ρ (x*y)) := by
    apply rigid_triple ρ d px py pp
    obtain ⟨i,hi,e⟩ := px
    obtain ⟨j,hj,f⟩ := py
    obtain ⟨k,hk,g⟩ := pp
    let r := i*(j*k)
    have hr : 0 < r := Nat.mul_pos hi (Nat.mul_pos hj hk)
    obtain ⟨q,qx,qy,qz,localOrder⟩ := Three.comparison w inj r
    have b : ρ.linHom ρ (y^r) = 1 := by
      rw [show r = j*(i*k) by unfold r; ac_rfl]
      exact adjoint_period f _
    have c : ρ.linHom ρ ((x*y)^r) = 1 := by
      rw [show r = k*(i*j) by unfold r; ac_rfl]
      exact adjoint_period g _
    exact AffineTriangle.constraint _ rig (Three.generate w inj) hr
      (adjoint_period e _) b c (adjoint_center ρ irr) q qx qy qz localOrder
  have unip : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g := fun g hg => (p g hg).quasiUnipotent
  rcases triple with a|b|c
  · exact integralModel_three_of_reflection ρ irr unip (.inl ⟨py,a⟩)
  · exact integralModel_three_of_reflection ρ irr unip (.inr ⟨px,b⟩)
  exact integral_of_product ρ irr p px py pp c

end CatLib.Frobenius.External

namespace CatLib.Frobenius.Sphere
open ColoredBraid External

/-- The three-strand rank-three case is already a theorem. -/
def RigidTracesBeyondTriple : Prop :=
  ∀ {I : Type 1} {n : ℕ}, 3 ≤ n → ∀ (w : Fin n → I)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V), 3 ≤ Module.finrank ℂ V →
    (4 ≤ n ∨ 4 ≤ Module.finrank ℂ V) → ρ.IsIrreducible →
    (Set.range fun g => LinearMap.det (ρ g)).Finite →
    (∀ g ∈ twists (stabilizer w), Periodic ρ g) →
    Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ)) → ReducedTraces ρ

theorem configuration_iff_beyond_triple :
    ConfigurationIntegrality ↔ RigidTracesBeyondTriple := by
  rw [configuration_iff_reduced]
  refine ⟨fun h _ _ hn w _ _ _ _ ρ d _ => h hn w ρ d,?_⟩
  intro h I n hn w V _ _ _ ρ d irr det p rig
  by_cases large : 4 ≤ n ∨ 4 ≤ Module.finrank ℂ V
  · exact h hn w ρ d large irr det p rig
  obtain rfl : n = 3 := by omega
  have unip : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g := fun g hg => (p g hg).quasiUnipotent
  exact (interval_traces_iff_reduced ρ unip).mp
    ((integralModel_iff_interval_traces ρ irr unip).mp
      (integralModel_rank_three_on_three ρ (by omega) irr p rig))

end CatLib.Frobenius.Sphere
