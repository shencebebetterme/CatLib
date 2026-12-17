/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:28:10 +08:00
-/
module

public import CatLib.Modular.CongruenceIntersection
public import CatLib.FusionCategory.Center.ProjectiveCongruence

/-! # The modular kernel inside Γ₁

Categorical versions of Bantay, *The kernel of the modular representation
and the Galois action in RCFT*, Theorem 3.
-/

@[expose] public section
namespace CatLib.FusionCenter
open CategoryTheory CongruenceProjection CongruenceSubgroup
open scoped Classical
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- For the canonical linear action of the spherical center,
`ker ρ ⊓ Γ₁(N) = Γ(N)` with `N` the twist order of the center. -/
theorem center_ker_inf_gammaOne [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist) :
    (centerModularRepresentation p hs r ht).ker ⊓ Gamma1 (ribbonTwistLevel r) =
      Gamma (ribbonTwistLevel r) := by
  let : NeZero (ribbonTwistLevel r) := ⟨(ribbonTwistLevel_pos r).ne'⟩
  exact inf_gammaOne_eq_gamma (centerCongruenceKernel p hs r ht)
    (fun m => (center_translation_mem_ker_iff p hs r ht m).mp)

/-- For the projective action of a complex modular category,
`ker ρ ⊓ Γ₁(N) = Γ(N)` with `N` the order of the ribbon twist. -/
theorem ribbon_projective_ker_inf_gammaOne [BraidedCategory C] (r : RibbonStructure C)
    (hm : r.IsModular ℂ) :
    (ribbonProjectiveRepresentation r hm).ker ⊓ Gamma1 (ribbonTwistLevel r) =
      Gamma (ribbonTwistLevel r) := by
  let : NeZero (ribbonTwistLevel r) := ⟨(ribbonTwistLevel_pos r).ne'⟩
  apply inf_gammaOne_eq_gamma ((ribbon_projective_gamma_le_ker_iff r hm _).mpr (dvd_refl _))
  intro m
  rw [MonoidHom.mem_ker, map_pow, ribbonProjectiveRepresentation_T, projective_translation_pow_eq_one_iff]
  exact id

end CatLib.FusionCenter
