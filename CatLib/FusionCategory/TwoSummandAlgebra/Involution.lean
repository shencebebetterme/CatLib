/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:32:26 +08:00
-/
module

public import CatLib.FusionCategory.TwoSummandAlgebra
public import CatLib.FusionCategory.LagrangianTransport

/-!
# Connected separable algebras supported on an involution

The two-summand splitting has just one nontrivial multiplication coefficient when
`X ⊗ X ≅ 𝟙`. Separability makes this coefficient invertible. Over an algebraically
closed field a change of scale on `X` then identifies any two such algebras.
-/

@[expose] public section
namespace CatLib.TwoSummandAlgebra.Splitting
open CategoryTheory Limits MonoidalCategory MonObj
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
  {X : C} {A B : Mon C}

/-- The product of the nonunit summands is an isomorphism onto the unit summand. -/
theorem exists_of_involution_of_separable (t : X ⊗ X ≅ 𝟙_ C)
    (sep : IsSeparableAlgebraObject A.X) (dim : Module.finrank k (𝟙_ C ⟶ A.X) = 1)
    (e : A.X ≅ (𝟙_ C) ⊞ X) :
    ∃ S : Splitting A X, S.trivalent = 0 ∧ IsIso S.cap := by
  let := FusionCategory.simpleUnit (C := C) k
  let : Simple X := CatLib.IsTensorInvertible.simple ⟨X, ⟨t⟩, ⟨t⟩⟩
  let : Simple (X ⊗ X) := Simple.of_iso t
  have hz : ∀ g : 𝟙_ C ⟶ X, g = 0 := by
    intro g
    have ne : biprod.inl ≫ e.inv ≠ 0 := by
      intro h
      exact id_nonzero (𝟙_ C) (by simpa using congrArg (fun f => f ≫ e.hom ≫ biprod.fst) h)
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one dim ne (g ≫ biprod.inr ≫ e.inv)
    simpa [Linear.smul_comp] using congrArg (fun f => f ≫ e.hom ≫ biprod.snd) hc.symm
  obtain ⟨S⟩ := exists_of_iso_of_unit_orthogonal k hz e
  let := RightModules.simple_regular_of_finrank_one k A.X
    (RightModules.semisimple_of_fusion k sep _) dim
  refine ⟨S, (cancel_epi t.inv).mp ?_, isIso_of_hom_simple (S.cap_ne_zero_of_regular k)⟩
  rw [comp_zero]
  exact hz _

/-- An involution supports at most one connected separable algebra on `𝟙 ⊞ X`. -/
theorem nonempty_iso_of_involution_of_separable [IsAlgClosed k] (t : X ⊗ X ≅ 𝟙_ C)
    (sa : IsSeparableAlgebraObject A.X) (da : Module.finrank k (𝟙_ C ⟶ A.X) = 1)
    (sb : IsSeparableAlgebraObject B.X) (db : Module.finrank k (𝟙_ C ⟶ B.X) = 1)
    (a : A.X ≅ (𝟙_ C) ⊞ X) (b : B.X ≅ (𝟙_ C) ⊞ X) : Nonempty (A ≅ B) := by
  let := FusionCategory.simpleUnit (C := C) k
  obtain ⟨S, hs, si⟩ := exists_of_involution_of_separable k t sa da a
  obtain ⟨T, ht, ti⟩ := exists_of_involution_of_separable k t sb db b
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (inv T.cap ≫ S.cap)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < (2 : ℕ))
  have eq : S.cap = r ^ 2 • T.cap := by
    rw [hr]
    simpa [Linear.comp_smul] using congrArg (fun f => T.cap ≫ f) hc.symm
  refine S.iso_of_scale T ?_ eq (by rw [hs, ht, smul_zero])
  rintro rfl
  have h := IsIso.inv_hom_id S.cap
  simp [eq] at h
  exact id_nonzero (𝟙_ C) h.symm

variable [BraidedCategory C]

/-- The product of the nonunit summands is an isomorphism onto the unit summand. -/
theorem exists_of_involution (t : X ⊗ X ≅ 𝟙_ C) (hA : IsConnectedEtaleAlgebraObject k A.X)
    (e : A.X ≅ (𝟙_ C) ⊞ X) :
    ∃ S : Splitting A X, S.trivalent = 0 ∧ IsIso S.cap :=
  exists_of_involution_of_separable k t hA.1.2 hA.2 e

/-- An involution supports at most one connected étale algebra on `𝟙 ⊞ X`. -/
theorem nonempty_iso_of_involution [IsAlgClosed k] (t : X ⊗ X ≅ 𝟙_ C)
    (hA : IsConnectedEtaleAlgebraObject k A.X) (hB : IsConnectedEtaleAlgebraObject k B.X)
    (a : A.X ≅ (𝟙_ C) ⊞ X) (b : B.X ≅ (𝟙_ C) ⊞ X) : Nonempty (A ≅ B) :=
  nonempty_iso_of_involution_of_separable k t hA.1.2 hA.2 hB.1.2 hB.2 a b

/-- A binary direct sum presentation with normalized unit and explicit multiplication. -/
theorem exists_diagonal (t : X ⊗ X ≅ 𝟙_ C) (hA : IsConnectedEtaleAlgebraObject k A.X)
    (e : A.X ≅ (𝟙_ C) ⊞ X) :
    ∃ (b : BinaryBicone (𝟙_ C) X) (j : A.X ≅ b.pt), Nonempty b.IsBilimit ∧
      η[A.X] ≫ j.hom = b.inl ∧ ∃ φ : X ⊗ X ≅ 𝟙_ C,
        ((b.inr ≫ j.inv) ⊗ₘ (b.inr ≫ j.inv)) ≫ μ[A.X] = φ.hom ≫ η[A.X] := by
  obtain ⟨S, hs, _⟩ := exists_of_involution k t hA e
  refine ⟨BinaryBiproduct.bicone _ _, S.iso, ⟨BinaryBiproduct.isBilimit _ _⟩, S.unit,
    asIso S.cap, ?_⟩
  change (S.inc ⊗ₘ S.inc) ≫ μ[A.X] = S.cap ≫ _
  rw [S.product, hs, zero_comp, add_zero]

end CatLib.TwoSummandAlgebra.Splitting
