/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 06:04:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketFixed
public import CatLib.FusionCategory.Frobenius.ThinPentagon

/-! # A packet cannot preserve a nonconstant affine function -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n r : ℕ} {S : Finset ℕ} {p q : S}
local notation "T" => bothEnds (S := S) n r
local notation "G" => orderedMoving (n := n) r 1 S
variable (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B]
    (b : cocycles₁ B)
local notation "ρ" => homogeneous b
local notation "M" => End ℂ (B × ℂ)

theorem thin_homogeneous {g : G} {v : B} (fixed : g ∈ fixesNegative b v)
    (small : Thin (B.ρ g - 1)) : Thin (ρ g - 1) := by
  let i := LinearMap.inl ℂ B ℂ
  have le : LinearMap.range (ρ g - 1) ≤ (LinearMap.range (B.ρ g - 1)).map i := by
    rintro _ ⟨⟨x,t⟩,rfl⟩
    refine ⟨_,⟨x - t • v,rfl⟩,?_⟩
    change (B.ρ g (x-t • v) - (x-t • v),(0 : ℂ)) = (B.ρ g x - t • b g - x,t-t)
    rw [← show B.ρ g v - v = b g from fixed,map_sub,map_smul,smul_sub,sub_self]
    congr 1
    abel
  exact (Submodule.finrank_mono le).trans ((Submodule.finrank_map_le _ _).trans small)

theorem packet_covector (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (irr : B.ρ.IsIrreducible)
    (hb : ∀ f : OrderedFace n S, TrivialAlong b (f.cut r).subtype)
    (bad : H1π B b ≠ 0) (gap : Gap p q) (A : M)
    (fixed : ∀ i, A * ρ (packetStep n r p q i) = A) (v w : B) : A (v,1) = A (w,1) := by
  let N := packet n r p q
  have : N.Normal := packet_normal ok gap hr
  have all (g : N) : A * ρ g.val = A := by
    have h : g.val ∈ Subgroup.closure (Set.range (packetStep n r p q)) := g.property
    generalize g.val = y at h ⊢
    induction h using Subgroup.closure_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact fixed i
    | one => rw [map_one,mul_one]
    | mul x y _ _ a c => rw [map_mul,← mul_assoc,a,c]
    | inv x _ h =>
      conv_lhs => lhs; rw [← h]
      rw [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  let L : Subrepresentation (part B N) := {
    toSubmodule := LinearMap.ker (A.comp (LinearMap.inl ℂ B ℂ))
    apply_mem_toSubmodule := by
      intro g x hx
      have e := LinearMap.congr_fun (all g) (x,0)
      change A (B.ρ g.val x - (0 : ℂ) • b g.val,0) = A (x,0) at e
      rw [zero_smul,sub_zero] at e
      exact e.trans hx }
  have full : L = ⊤ := by
    apply full_support b N irr
    · rintro ⟨u,hu⟩
      exact bad (packet_detect B b ok size hb hr irr gap u (fun i => hu (motion_mem i)))
    refine ⟨w,fun g => ?_⟩
    have e := LinearMap.congr_fun (all g) (w,1)
    change A (B.ρ g.val w - (1 : ℂ) • b g.val,1) = A (w,1) at e
    rw [one_smul] at e
    have z := sub_eq_zero.mpr e
    rw [← map_sub,Prod.mk_sub_mk,sub_self] at z
    exact z
  have e : A (v-w,0) = 0 := show v-w ∈ L.toSubmodule by rw [full]; trivial
  rw [← sub_eq_zero,← map_sub,Prod.mk_sub_mk,sub_self]
  exact e

end CatLib.Frobenius.External.Chord
