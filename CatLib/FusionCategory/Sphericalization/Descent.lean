/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.Rules

/-! # Spherical descent along a choice of signed lifts -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization

open CategoryTheory CategoryTheory.MonoidalCategory CatLib
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] (sd : SelfDualSimples C)

/-- A choice of lifts with no opposite summands in any tensor product gives a
spherical pivot on the original category. The pivot is constructed by extension
from all simple tensor channels. -/
theorem spherical_of_selected_lifts
    (s : ∀ i : SimpleClass C, NormalizedLift i.rep ((SphericalCover.fourthSquare (comparison sd)).app i.rep))
    (selected : ∀ i j l : SimpleClass C, Module.finrank ℂ
      ((channelOperator (s l) ((s i).tensor (fourthDual_monoidal sd) (s j))).eigenspace (-1)) = 0) :
    AdmitsSphericalStructure C := by
  obtain ⟨p, _⟩ := pivotal_of_vanishing_negative_channels _ (fourthDual_monoidal sd) s selected
  exact ⟨p, fun X => FusionCenter.pivotalDimension_iso p (objectSelfDual sd X).some⟩

/-- Equality of signed and unsigned coefficients after choosing the signs is
the numerical form of the section criterion. -/
theorem spherical_of_signed_coefficients
    (s : ∀ i : SimpleClass C, NormalizedLift i.rep ((SphericalCover.fourthSquare (comparison sd)).app i.rep))
    (agree : ∀ i j l : SimpleClass C,
      let T := channelOperator (s l) ((s i).tensor (fourthDual_monoidal sd) (s j))
      (Module.finrank ℂ (T.eigenspace 1) : ℤ) - Module.finrank ℂ (T.eigenspace (-1)) =
        fusionMultiplicity ℂ i.rep j.rep l.rep) : AdmitsSphericalStructure C := by
  apply spherical_of_selected_lifts sd s
  intro i j l
  have plus := signed_multiplicities_add (s l) ((s i).tensor (fourthDual_monoidal sd) (s j))
  have minus := agree i j l
  dsimp only at minus
  change _ + _ = fusionMultiplicity ℂ i.rep j.rep l.rep at plus
  omega

/-- Sign used to replace a selected basis object by its other lift. -/
def signInt (b : Bool) : ℤ := if b then -1 else 1

private theorem pureEigen {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (h : Function.Involutive T) (z : ℤ) (hz : z = 1 ∨ z = -1)
    (he : z * ((Module.finrank ℂ (T.eigenspace 1) : ℤ) - Module.finrank ℂ (T.eigenspace (-1))) =
      Module.finrank ℂ V) (f : V) : T f = (z : ℂ) • f := by
  have sum := Submodule.finrank_add_eq_of_isCompl (signed_eigenspaces_isCompl T h)
  rcases hz with rfl | rfl
  · have eq : Module.finrank ℂ (T.eigenspace 1) = Module.finrank ℂ V := by omega
    have mem : f ∈ T.eigenspace 1 := (Submodule.eq_top_of_finrank_eq eq) ▸ Submodule.mem_top
    simpa only [Int.cast_one] using Module.End.mem_eigenspace_iff.mp mem
  · have eq : Module.finrank ℂ (T.eigenspace (-1)) = Module.finrank ℂ V := by omega
    have mem : f ∈ T.eigenspace (-1) := (Submodule.eq_top_of_finrank_eq eq) ▸ Submodule.mem_top
    simpa only [Int.cast_neg,Int.cast_one] using Module.End.mem_eigenspace_iff.mp mem

/-- If re-signing the canonical basis makes every signed coefficient equal to
the underlying fusion coefficient, the original category admits a spherical
structure. The input involves only integer coefficients of the canonical cover. -/
theorem spherical_of_resigned (b : SimpleClass C → Bool)
    (agree : ∀ i j l : SimpleClass C, (signInt (b i) * signInt (b j) * signInt (b l)) *
      signedCoefficient sd i j l = fusionMultiplicity ℂ i.rep j.rep l.rep) :
    AdmitsSphericalStructure C := by
  let s (i : SimpleClass C) := lift sd i.rep
  let r (i : SimpleClass C) := signInt (b i)
  let v (i : SimpleClass C) := if b i then (s i).opposite else s i
  have comp (i : SimpleClass C) : (v i).1.hom = (r i : ℂ) • (s i).1.hom := by
    cases hi : b i <;> simp [v,r,hi,signInt]
  have square (i : SimpleClass C) : (r i : ℂ) ^ 2 = 1 := by cases hi : b i <;> norm_num [r,signInt,hi]
  obtain ⟨p, _, _⟩ := pivotal_of_simple_tensor_channels _ v (fun i j l f => by
    let t := (s i).tensor (fourthDual_monoidal sd) (s j)
    let z := r i * r j * r l
    have hz : z = 1 ∨ z = -1 := by
      cases hi : b i <;> cases hj : b j <;> cases hl : b l <;> simp [z,r,signInt,hi,hj,hl]
    have eig := pureEigen (channelOperator (s l) t) (channelOperator_involutive _ _) z hz (agree i j l) f
    have base : (s l).1.hom ≫ (doubleDual C).map f = (z : ℂ) • (f ≫ t.1.hom) := by
      simpa [channelOperator, Linear.smul_comp, Category.assoc] using (eig =≫ t.1.hom)
    have tensorEq : (((r i : ℂ) • (s i).1.hom) ⊗ₘ ((r j : ℂ) • (s j).1.hom)) =
        ((r i : ℂ) * (r j : ℂ)) • ((s i).1.hom ⊗ₘ (s j).1.hom) := by
      simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
        MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]
    rw [comp, comp, comp, tensorEq, Linear.smul_comp, Linear.comp_smul, Linear.smul_comp, base, smul_smul]
    change ((r i : ℂ) * r j) • (f ≫ t.1.hom) = ((r l : ℂ) * (z : ℂ)) • (f ≫ t.1.hom)
    apply congrArg (· • (f ≫ t.1.hom))
    dsimp [z]
    push_cast
    linear_combination -(r i : ℂ) * (r j : ℂ) * square l)
  exact ⟨p, fun X => FusionCenter.pivotalDimension_iso p (objectSelfDual sd X).some⟩

end CatLib.SelfDualSphericalization
