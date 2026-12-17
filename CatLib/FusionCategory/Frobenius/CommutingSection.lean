/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:15:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StrandDescent
public import CatLib.FusionCategory.Frobenius.SemisimpleBlocks
public import CatLib.FusionCategory.Frobenius.NormalRestriction
public import CatLib.FusionCategory.Frobenius.SimplePentagon

/-! # Restricting a simple representation to a commuting section

The image of the section is normal in the image of the whole group.
Every translate by the kernel intertwines the section action.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.StrandDescent
open Module RankOneUpdate Constituent Boundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (p : G →* H) (s : H →* G)

structure Commuting : Prop where
  retract : ∀ y, p (s y) = y
  commute : ∀ k, p k = 1 → ∀ y, Commute (ρ k) (ρ (s y))

namespace Commuting

variable {ρ p s} (c : Commuting ρ p s)
local notation "σ" => (ρ.comp s)

include c

theorem factor (g : G) : ∃ k, p k = 1 ∧ g = k * s (p g) :=
  ⟨g*(s (p g))⁻¹,by rw [map_mul,map_inv,c.retract,mul_inv_cancel],
    (inv_mul_cancel_right _ _).symm⟩

theorem conjugate (g : G) (y : H) :
    ρ (g * s y * g⁻¹) = ρ (s (p g * y * (p g)⁻¹)) := by
  obtain ⟨k,hk,e⟩ := c.factor g
  rw [map_mul s,map_mul s,map_inv s]
  nth_rw 1 2 [e]
  rw [show k*s (p g)*s y*(k*s (p g))⁻¹ =
    k*(s (p g)*s y*(s (p g))⁻¹)*k⁻¹ by group]
  rw [← map_inv s,← map_mul s,← map_mul s,map_mul ρ,map_mul ρ,(c.commute k hk _).eq,
    mul_assoc,← map_mul ρ,mul_inv_cancel,map_one,mul_one]

theorem semisimple [FiniteDimensional ℂ V] (irr : ρ.IsIrreducible) :
    Representation.IsSemisimpleRepresentation (ρ.comp s) := by
  let N := (ρ.toHomUnits.comp s).range.comap ρ.toHomUnits
  have mem (y : H) : s y ∈ N := ⟨y,rfl⟩
  have get (k : G) (hk : k ∈ N) : ∃ y, ρ (s y) = ρ k := by
    obtain ⟨y,e⟩ := hk
    exact ⟨y,congrArg Units.val e⟩
  have norm : N.Normal := by
    constructor
    intro k hk g
    obtain ⟨y,e⟩ := get k hk
    refine ⟨p g * y * (p g)⁻¹,Units.ext ?_⟩
    change ρ (s _) = ρ (g*k*g⁻¹)
    rw [← c.conjugate,map_mul,map_mul,e,map_mul,map_mul]
  have ss := normal_restriction ρ N inferInstance
  let E : Subrepresentation (σ) ≃o Subrepresentation (ρ.comp N.subtype) := {
    toFun U := {
      toSubmodule := U.toSubmodule
      apply_mem_toSubmodule := by
        intro k v hv
        obtain ⟨y,e⟩ := get k.val k.property
        change ρ k.val v ∈ U
        rw [← e]; exact U.apply_mem_toSubmodule y hv }
    invFun U := {
      toSubmodule := U.toSubmodule
      apply_mem_toSubmodule := fun y => U.apply_mem_toSubmodule ⟨_,mem y⟩ }
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := Iff.rfl }
  exact E.complementedLattice_iff.mpr ss

omit c in
theorem schur [FiniteDimensional ℂ V] (irr : ρ.IsIrreducible) (X : End ℂ V)
    (h : ∀ y, Commute (ρ y) X) : Scalar X := by
  have : Nontrivial V := by
    by_contra! sub
    apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
    apply SetLike.ext
    intro x
    rw [Subsingleton.elim x 0]
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  obtain ⟨a,ha⟩ := End.exists_eigenvalue X
  let P : Subrepresentation ρ := {
    toSubmodule := X.eigenspace a
    apply_mem_toSubmodule := fun y => keeps_eigen (h y) a }
  have e : X.eigenspace a = ⊤ := congrArg Subrepresentation.toSubmodule
    ((eq_bot_or_eq_top P).resolve_left (fun e => ha (congrArg Subrepresentation.toSubmodule e)))
  exact ⟨a,LinearMap.ext fun v => End.mem_eigenspace_iff.mp
    (show v ∈ X.eigenspace a by rw [e]; trivial)⟩

end Commuting
end CatLib.Frobenius.External.StrandDescent
