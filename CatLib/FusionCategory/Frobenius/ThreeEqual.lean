/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:28:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ThreeComparison
public import CatLib.FusionCategory.Frobenius.IntegralTriangle
public import CatLib.FusionCategory.Frobenius.ThreeActions

/-! # Integral monodromy for three equal colors

In the adjoint representation the central full twist acts trivially.
The two elliptic generators therefore have orders dividing three
and two. Their product is a half twist.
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
theorem Three.adjoint_period {G : Type} [Group G] {ρ : Representation ℂ G V}
    {g : G} {r : ℕ} (h : ρ (g^r) = 1) (m : ℕ) : ρ.linHom ρ (g^(r*m)) = 1 := by
  have e : ρ (g^(r*m)) = 1 := by rw [pow_mul,map_pow,h,one_pow]
  have inv : ρ (g^(r*m))⁻¹ = 1 := by
    rw [← mul_one (ρ _),← e,← map_mul,inv_mul_cancel,map_one,e]
  apply LinearMap.ext
  intro T
  change ρ (g^(r*m)) * (T * ρ (g^(r*m))⁻¹) = T
  rw [e,inv,one_mul,mul_one]

theorem Three.scalar_center (ρ : Representation ℂ (stabilizer w) V) (irr : ρ.IsIrreducible) :
    ∃ a : ℂ, ρ (Three.total w) = a • 1 := by
  let z := Three.total w
  have comm (g : stabilizer w) : Commute z g := Subtype.ext (full_central g.val).eq
  let T : Representation.IntertwiningMap ρ ρ := ⟨ρ z,fun g => ((comm g).map ρ).eq⟩
  obtain ⟨a,ha⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).surjective T
  exact ⟨a,(congrArg Representation.IntertwiningMap.toLinearMap ha).symm⟩

theorem Three.adjoint_center (ρ : Representation ℂ (stabilizer w) V) (irr : ρ.IsIrreducible) :
    ρ.linHom ρ (Three.total w) = 1 := by
  let z := Three.total w
  obtain ⟨a,eq⟩ := Three.scalar_center ρ irr
  change ρ z = a • 1 at eq
  apply LinearMap.ext
  intro U
  change ρ z * (U * ρ z⁻¹) = U
  have e : ρ z * U = U * ρ z := by rw [eq,smul_mul_assoc,one_mul,mul_smul_comm,mul_one]
  rw [← mul_assoc,e,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

open Three in
theorem integralModel_three_equal_quasi (ρ : Representation ℂ (stabilizer w) V)
    (same : ∀ i j, w i = w j) (irr : ρ.IsIrreducible)
    (p : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    IntegralModel ρ := by
  have mem (g : GroupOn 3) : g ∈ stabilizer w := funext fun i => same _ _
  let A : stabilizer w := ⟨a,mem _⟩
  let B : stabilizer w := ⟨b,mem _⟩
  let x := (A*B)⁻¹
  let y := A*B*A
  have xy : x*y = A := inv_mul_cancel_left _ _
  have cube : (x⁻¹)^3 = total w := by rw [show x⁻¹ = A*B from inv_inv _]; exact Subtype.ext cube_full
  have sq : y^2 = total w := Subtype.ext half_full
  have center : QuasiUnipotent ρ (total w) := p _ (show DiskTwist (total w).val from .full 3)
  have px : QuasiUnipotent ρ x := by
    simpa only [inv_inv] using (QuasiUnipotent.root (by decide : 0 < 3)
      (show QuasiUnipotent ρ ((x⁻¹)^3) by rwa [cube])).inv
  have py : QuasiUnipotent ρ y := QuasiUnipotent.root (by decide : 0 < 2) (by rwa [sq])
  have pt : QuasiUnipotent ρ (x*y) := by
    rw [xy]
    exact QuasiUnipotent.root (by decide : 0 < 2)
      (p _ (show DiskTwist (A^2).val from (three_outer ⟨1,by decide⟩).disk))
  have gen (K : Subgroup (stabilizer w)) (hx : x ∈ K) (hy : y ∈ K) (_ : total w ∈ K) :
      ⊤ ≤ K := by
    have ha : A ∈ K := xy ▸ K.mul_mem hx hy
    have hb : B ∈ K := inv_mul_cancel_left A B ▸
      K.mul_mem (K.inv_mem ha) (show A*B ∈ K from inv_inv (A*B) ▸ K.inv_mem hx)
    have le := generate_all (K.map (stabilizer w).subtype) ⟨A,ha,rfl⟩ ⟨B,hb,rfl⟩
    intro g _
    obtain ⟨k,hk,e⟩ := le (Subgroup.mem_top g.val)
    exact (show k = g from Subtype.ext e) ▸ hk
  apply Reflection.integral_triangle_quasi ρ irr gen px py pt center (scalar_center ρ irr)
  have cz := adjoint_center ρ irr
  have cx : ρ.linHom ρ (x^3) = 1 := by
    have g : (x^3)⁻¹ = total w := by rwa [← inv_pow]
    rw [← inv_inv (x^3),g]
    exact (show ρ.linHom ρ (total w)⁻¹ = 1 by
      rw [← mul_one (ρ.linHom ρ _),← cz,← map_mul,inv_mul_cancel,map_one,cz])
  have cy : ρ.linHom ρ (y^2) = 1 := by rwa [sq]
  have ct : ρ.linHom ρ ((x*y)^0) = 1 := by rw [pow_zero,map_one]
  apply AffineTriangle.of_local_actions _ rig gen cx cy ct cz
  intro X Y u v _ _ _ point
  obtain ⟨f,hx,hy,ha,hz⟩ := full_action X Y u v
  refine ⟨f.comp (stabilizer w).subtype,hx,hy,hz,?_⟩
  intro g hg
  rw [MonoidHom.comp_apply]
  change IsOfFinOrder (f g.val) ∨ AffineTriangle.Fixed (f g.val)
  rcases disk_cases hg with e|e|⟨t,e⟩
  · left; rw [e,map_one]; exact IsOfFinOrder.one
  · left; rw [e,hz]; exact IsOfFinOrder.one
  right
  rw [e,map_mul,map_mul,map_inv,map_pow,ha]
  obtain ⟨s,hs⟩ := point
  refine ⟨f t s,?_⟩
  rw [Equiv.Perm.mul_apply,show (f t)⁻¹ (f t s) = s from (f t).symm_apply_apply _,
    Equiv.Perm.mul_apply,pow_two,Equiv.Perm.mul_apply,hs,hs]

open Three in
theorem integralModel_three_equal (ρ : Representation ℂ (stabilizer w) V)
    (same : ∀ i j, w i = w j) (irr : ρ.IsIrreducible)
    (p : ∀ g ∈ twists (stabilizer w), Periodic ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    IntegralModel ρ := by
  exact integralModel_three_equal_quasi ρ same irr (fun g hg => (p g hg).quasiUnipotent) rig

end CatLib.Frobenius.External
