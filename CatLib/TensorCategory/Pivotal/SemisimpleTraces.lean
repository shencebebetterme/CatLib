/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Semisimple.SemisimpleDuality
public import CatLib.TensorCategory.FiniteTensor
public import CatLib.TensorCategory.Pivotal.Basic

/-! # Nonvanishing of the quantum traces of a simple object -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]

/-- When a simple object occurs once in a semisimple object, any two nonzero
maps from and back to the simple have nonzero composite. -/
theorem nonzero_comp_of_multiplicity_one {U V : C} [Simple U] (ss : IsFiniteSemisimple V)
    (dim : Module.finrank k (U ⟶ V) = 1) {i : U ⟶ V} (hi : i ≠ 0) (p : V ⟶ U) [Epi p] :
    i ≫ p ≠ 0 := by
  have := ss.isSplitEpi p
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' i hi).mp dim (section_ p)
  intro h
  apply id_nonzero U
  rw [← IsSplitEpi.id p, ← hc, Linear.smul_comp, h, smul_zero]

variable [IsAlgClosed k] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [IsTensorCategory k C]

include k in
/-- EGNO 4.8.4, left quantum trace. The semisimple tensor category may have
infinitely many isomorphism classes of simples. -/
theorem leftQuantumTrace_ne_zero_of_semisimple (ss : ∀ Y : C, IsFiniteSemisimple Y)
    {X : C} [Simple X] (a : X ≅ (doubleDual C).obj X) : leftQuantumTrace a.hom ≠ 0 := by
  let : Simple (𝟙_ C) := (ss _).simple_of_scalar_end k (IsTensorCategory.unit_scalars (k := k))
  let : Simple (Xᘁ) := (simple_duals_of_semisimple k X (ss _) (ss _)).2
  let p := a.hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ)
  have he : Epi (ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ)) :=
    (coevaluation_mono_evaluation_epi (Xᘁ : C) ((Xᘁ : C)ᘁ) (id_nonzero _)).2
  have : Epi p := epi_comp' (f := (whiskerRightIso a (Xᘁ : C)).hom) inferInstance he
  let E := (Linear.homCongr k (λ_ X).symm (Iso.refl X)) ≪≫ₗ tensorRightHomLinearEquiv k _ X (Xᘁ) X
  exact fun h => nonzero_comp_of_multiplicity_one k (ss _)
    (E.finrank_eq.symm.trans (finrank_endomorphism_simple_eq_one k X))
    (exactPairing_maps_ne_zero X (Xᘁ) (id_nonzero X)).1 p (congrArg End.asHom h)

include k in
/-- EGNO 4.8.4, right quantum trace with the opposite choice of dual. -/
theorem rightQuantumTrace_ne_zero_of_semisimple (ss : ∀ Y : C, IsFiniteSemisimple Y)
    {X : C} [Simple X] (a : X ≅ (ᘁ(ᘁX) : C)) : rightQuantumTrace a.hom ≠ 0 := by
  let : Simple (𝟙_ C) := (ss _).simple_of_scalar_end k (IsTensorCategory.unit_scalars (k := k))
  let : Simple (ᘁX) := (simple_duals_of_semisimple k X (ss _) (ss _)).1
  let : Simple (ᘁ(ᘁX)) := Simple.of_iso a.symm
  let p := (ᘁX : C) ◁ a.hom ≫ ε_ (ᘁ(ᘁX) : C) (ᘁX : C)
  have he : Epi (ε_ (ᘁ(ᘁX) : C) (ᘁX : C)) :=
    (coevaluation_mono_evaluation_epi (ᘁ(ᘁX) : C) (ᘁX : C) (id_nonzero _)).2
  have : Epi p := epi_comp' (f := (whiskerLeftIso (ᘁX : C) a).hom) inferInstance he
  let E := (Linear.homCongr k (ρ_ X).symm (Iso.refl X)) ≪≫ₗ tensorLeftHomLinearEquiv k _ (ᘁX) X X
  exact fun h => nonzero_comp_of_multiplicity_one k (ss _)
    (E.finrank_eq.symm.trans (finrank_endomorphism_simple_eq_one k X))
    (exactPairing_maps_ne_zero (ᘁX : C) X (id_nonzero _)).1 p (congrArg End.asHom h)

end CatLib
