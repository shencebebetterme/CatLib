/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:43:02 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.Conjugate

/-! # Transport of projective representations along a change of lifts

The restriction and rescaling functor does not depend on the chosen element
of the ambient group realizing a given isomorphism by conjugation.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep.Conjugate
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type u} {G : Type v} [Field k] [Group G]
    {H K : Subgroup G} {ψ : H → H → kˣ} {χ : K → K → kˣ}
    (e : H ≃* K) (a : H → kˣ)
    (ha : ∀ g h, ψ g h * a (g * h) = a g * a h * χ (e g) (e h))
    (ha1 : a 1 = 1)

/-- Restrict along `e` and multiply each chosen lift by the cochain `a`.
The functor is the identity on underlying vector spaces and maps. -/
def rescale : ProjectiveRep χ ⥤ ProjectiveRep ψ where
  obj X := {
    V := X.V
    ρ := fun g => (a g : k) • X.ρ (e g)
    ρ_one := by simp [ha1]
    ρ_mul g h := by
      have t := congrArg Units.val (ha g h)
      simp only [Units.val_mul] at t
      refine LinearMap.ext fun z => ?_
      change (a g : k) • X.ρ (e g) ((a h : k) • X.ρ (e h) z) =
        (ψ g h : k) • (a (g * h) : k) • X.ρ (e (g * h)) z
      rw [map_smul, X.ρ_mul_apply, map_mul, smul_smul, smul_smul, smul_smul, t] }
  map f := ⟨f.hom, fun g z => by
    change f.hom.hom ((a g : k) • _) = (a g : k) • _
    rw [map_smul, f.comm]⟩

instance : (rescale e a ha ha1).Additive where map_add := rfl
instance : (rescale e a ha ha1).Linear k where map_smul _ _ := rfl

@[simp] theorem rescale_ρ (X : ProjectiveRep χ) (g : H) (z : X.V) :
    ((rescale e a ha ha1).obj X).ρ g z = (a g : k) • X.ρ (e g) z := rfl

/-- Inverse cochains cancel, and both natural isomorphisms are identities
after forgetting the action. -/
def rescaleEquivalence : ProjectiveRep χ ≌ ProjectiveRep ψ where
  functor := rescale e a ha ha1
  inverse := rescale e.symm (fun g => (a (e.symm g))⁻¹) (inverse_cochain e a ha)
    (by simp [ha1])
  unitIso := NatIso.ofComponents (fun X => isoMk (Iso.refl X.V) (fun g z => by
    change X.ρ g z = ((a (e.symm g))⁻¹ : kˣ).val •
      (a (e.symm g) : k) • X.ρ (e (e.symm g)) z
    rw [MulEquiv.apply_symm_apply, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]))
    (fun _ => rfl)
  counitIso := NatIso.ofComponents (fun X => isoMk (Iso.refl X.V) (fun g z => by
    change (a g : k) • ((a (e.symm (e g)))⁻¹ : kˣ).val • X.ρ (e.symm (e g)) z = X.ρ g z
    rw [MulEquiv.symm_apply_apply, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]))
    (fun _ => rfl)
  functor_unitIso_comp _ := rfl

instance : (rescale e a ha ha1).IsEquivalence :=
  (rescaleEquivalence e a ha ha1).isEquivalence_functor

end CatLib.ProjectiveRep.Conjugate
