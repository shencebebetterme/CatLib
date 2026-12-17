/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 01:07:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DeletionFixed
public import CatLib.FusionCategory.Frobenius.DeletionRetraction

/-! # Scalar action of the kernel in odd rank -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Forget
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals RankOneUpdate
  Constituent OrderedCover Hexagon FourStrands
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {I : Type*} {w : Fin 4 → I}


local notation "M" => End ℂ V
variable [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ (stabilizer w) V)

theorem scalar_of_trivial (irr : (ordered ρ).IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    {g : stabilizer w} (e : adjoint ρ g = 1) : Scalar (ρ g) := by
  apply scalar_of_interval_central ρ irr q
  intro x _
  exact ((fix_iff ρ g (ρ x)).mp (by rw [e]; rfl)).symm

theorem commute_odd (dim : Odd (finrank ℂ V)) (g h : stabilizer w)
    (sq : adjoint ρ (g^2) = 1) (c : Scalar (ρ (g*h*g⁻¹*h⁻¹))) :
    Commute (ρ g) (ρ h) := by
  obtain ⟨t,e⟩ := c
  have power : t^(finrank ℂ V) = 1 := by
    have d := congrArg LinearMap.det e
    rw [LinearMap.det_smul,map_one,mul_one] at d
    rw [← d]
    let χ := LinearMap.det.comp ρ
    change χ (g*h*g⁻¹*h⁻¹) = 1
    rw [map_mul,map_mul,map_mul,mul_right_comm _ (χ h),← map_mul,mul_inv_cancel,
      map_one,one_mul,← map_mul,mul_inv_cancel,map_one]
  let A := (adjoint ρ g).val
  have act : A (ρ h) = t • ρ h := by
    change ρ g * (ρ h * ρ g⁻¹) = t • ρ h
    rw [← mul_assoc,← map_mul,← map_mul,← inv_mul_cancel_right (g*h*g⁻¹) h,
      map_mul,e,smul_mul_assoc,one_mul]
  have aa : A * A = 1 := by
    unfold adjoint at sq
    rw [pow_two,map_mul] at sq
    exact congrArg Units.val sq
  have square : t^2 = 1 := by
    have v : t^2 • ρ h = ρ h := by
      rw [pow_two,mul_smul,← act,← map_smul,← act,← End.mul_apply,aa,End.one_apply]
    have u := congrArg (fun X : M => X * ρ h⁻¹) v
    rw [smul_mul_assoc,← map_mul,mul_inv_cancel,map_one] at u
    exact (smul_left_injective ℂ (one_ne_zero : (1 : M) ≠ 0)) (u.trans (one_smul ℂ _).symm)
  obtain ⟨k,hk⟩ := dim
  rw [hk,pow_succ,pow_mul,square,one_pow,one_mul] at power
  exact (fix_iff ρ g _).mp (act.trans (by rw [power,one_smul]))

theorem commute_three (dim : finrank ℂ V = 3) (g h : stabilizer w)
    (sq : adjoint ρ (g^2) = 1) (c : Scalar (ρ (g*h*g⁻¹*h⁻¹))) :
    Commute (ρ g) (ρ h) :=
  commute_odd ρ (by rw [dim]; exact ⟨1,rfl⟩) g h sq c

theorem kernel_scalar_odd (irr : (ordered ρ).IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (dim : Odd (finrank ℂ V)) {j : Sheet} {f : P →* (End ℂ M)ˣ}
    (fac : ∀ t : Pure w, adjoint ρ t.val = f (restrictPure w j t)) (r : Retraction w j)
    (g : stabilizer w) (hg : r.p g = 1) : Scalar (ρ g) := by
  have kill (x : stabilizer w) (hx : r.p x = 1) (p : perm w x = 1) : adjoint ρ x = 1 := by
    have e : restrictPure w j ⟨x,p⟩ = 1 := Subtype.ext (r.kernel x hx p)
    exact (fac ⟨x,p⟩).trans (by rw [e,map_one])
  have sq := kill (g^2) (by rw [map_pow,hg,one_pow]) (by rw [map_pow]; exact r.square g hg)
  apply scalar_of_interval_central ρ irr q
  intro h hh
  have ph : perm w h = 1 := (show DiskTwist h.val from intervalGenerators_twist w hh).pure
  apply Commute.symm
  apply commute_odd ρ dim g h sq
  apply scalar_of_trivial ρ irr q
  apply kill
  · simp [hg]
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,ph,inv_one,mul_one,mul_one,mul_inv_cancel]

theorem kernel_scalar (irr : (ordered ρ).IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (dim : finrank ℂ V = 3) {j : Sheet} {f : P →* (End ℂ M)ˣ}
    (fac : ∀ t : Pure w, adjoint ρ t.val = f (restrictPure w j t)) (r : Retraction w j)
    (g : stabilizer w) (hg : r.p g = 1) : Scalar (ρ g) :=
  kernel_scalar_odd ρ irr q (by rw [dim]; exact ⟨1,rfl⟩) fac r g hg

end CatLib.Frobenius.External.Forget
