/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:07:52 +08:00
-/
module

public import CatLib.FusionCategory.Center.IdentityAut
public import CatLib.TensorCategory.Semisimple.GradingCharacter

/-! # Monodromy character of the fermion in a three-simple category -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory TensorIdentityAut FusionCenter Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

/-- Every nonidentity tensor involution fixes the vacuum and fermion and
negates the spin line. This part uses only the fusion rules. -/
theorem ising_character_of_involution (e : Fin 3 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (spin : (e 1).rep ⊗ (e 2).rep ≅ (e 2).rep)
    (t : TensorIdentityAut C) (ht : t ≠ 1) (t2 : t * t = 1) (i : Fin 3) :
    (t.simpleScalar ℂ (e i) : ℂ) = if i = 2 then -1 else 1 := by
  have unit : (t.simpleScalar ℂ (e 0) : ℂ) = 1 := by
    let h := eqToIso (congrArg SimpleClass.rep hu) ≪≫ fusionUnitClassRepIso ℂ
    let u := whiskerRightIso h (e 2).rep ≪≫ λ_ (e 2).rep
    have ne : u.inv ≠ 0 := fun hz => id_nonzero _ (by rw [← u.inv_hom_id,hz,zero_comp])
    have f := t.simpleScalar_tensor ℂ _ _ _ ne
    exact congrArg Units.val (mul_right_cancel (f.symm.trans (one_mul _).symm))
  have fermion : (t.simpleScalar ℂ (e 1) : ℂ) = 1 := by
    have ne : spin.inv ≠ 0 := fun hz => id_nonzero _ (by rw [← spin.inv_hom_id,hz,zero_comp])
    have f := t.simpleScalar_tensor ℂ _ _ _ ne
    exact congrArg Units.val (mul_right_cancel (f.symm.trans (one_mul _).symm))
  have sign : (t.simpleScalar ℂ (e 2) : ℂ) = -1 := by
    have z : (t.simpleScalar ℂ (e 2) : ℂ)^2 = 1 := by
      have v := congrArg (fun s : TensorIdentityAut C => s.app (e 2).rep) t2
      apply smul_left_injective ℂ (id_nonzero (e 2).rep)
      rw [mul_app,t.simpleScalar_spec ℂ, Linear.smul_comp,Category.id_comp,smul_smul] at v
      dsimp only
      rw [sq,one_smul]
      exact v
    rcases sq_eq_one_iff.mp z with pos | neg
    · have tt : t = 1 := by
        apply TensorIdentityAut.ext
        intro X
        apply hom_ext_from_simple ℂ
        intro j f
        obtain ⟨k,rfl⟩ := e.surjective j
        have a : (t.simpleScalar ℂ (e k) : ℂ) = 1 := by fin_cases k <;> assumption
        rw [t.naturality, t.simpleScalar_spec ℂ,a,one_smul,Category.id_comp]
        simp
      exact (ht tt).elim
    exact neg
  fin_cases i
  · exact unit
  · exact fermion
  · exact sign

/-- A nontrivial invertible involution fixing the third simple acts
by monodromy as the sign on that simple. -/
theorem ising_character (nd : IsMugerNondegenerate C) (e : Fin 3 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (spin : (e 1).rep ⊗ (e 2).rep ≅ (e 2).rep)
    (w : (Skeleton C)ˣ) (hw : orderOf w = 2) (i : Fin 3) :
    ((monodromyHom C w).simpleScalar ℂ (e i) : ℂ) = if i = 2 then -1 else 1 := by
  refine ising_character_of_involution e hu spin (monodromyHom C w) ?_ ?_ i
  · intro h
    have eq : w = 1 := monodromyHom_injective ℂ nd (h.trans (map_one _).symm)
    simp [eq] at hw
  · rw [← sq, ← map_pow, show w ^ 2 = 1 from hw ▸ pow_orderOf_eq_one w, map_one]

end CatLib.ModularHeight
