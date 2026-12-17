/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 01:09:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DeletionKernel
public import CatLib.FusionCategory.Frobenius.StrandDescent

/-! # Descent of rigidity and integrality through a deletion -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Forget
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals RankOneUpdate
  Constituent OrderedCover Hexagon FourStrands
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {I : Type*} {w : Fin 4 → I}


open groupCohomology
variable {j : Sheet} (r : Retraction w j) (ρ : Representation ℂ (stabilizer w) V)
    (sc : ∀ g, r.p g = 1 → Scalar (ρ g))
abbrev via : Representation ℂ (stabilizer r.u) V := ρ.comp r.s
local notation "σ" => via r ρ

def Retraction.split : StrandDescent.Split w r.u :=
  ⟨r.p,r.s,r.section_eq,r.send_disk⟩

include sc

theorem descend_simple (irr : ρ.IsIrreducible) : (σ).IsIrreducible :=
  StrandDescent.descend_simple r.split ρ sc irr

theorem descend_rigid (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    Parabolic (twists (stabilizer r.u)) (Rep.of ((σ).linHom (σ))) :=
  StrandDescent.descend_rigid r.split ρ sc rig

variable [FiniteDimensional ℂ V]

theorem ascend (irr : ρ.IsIrreducible) (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (model : IntegralModel (σ)) (dim : 0 < finrank ℂ V) : IntegralModel ρ :=
  StrandDescent.ascend r.split ρ sc irr q model dim

end CatLib.Frobenius.External.Forget
