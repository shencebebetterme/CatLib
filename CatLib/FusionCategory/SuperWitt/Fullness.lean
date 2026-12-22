/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:19:59 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.PrimePowerDescent
public import CatLib.FusionCategory.Center.IdentityAutTransport
public import CatLib.FusionCategory.Witt.CentralFunctor
public import CatLib.TensorCategory.ExactSequence.Central.Projection

/-! # Braided tensor functors out of slightly degenerate fusion categories

The right adjoint takes transparent objects to transparent objects.
At the unit its value cannot contain the odd line, since a braided tensor
functor cannot kill the fermion. The projection formula gives full faithfulness.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.Monoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D] {F : C ⥤ D} [F.Braided] {R : D ⥤ C} (a : F ⊣ R)

include a in
theorem centralizes_rightAdjoint [RightRigidCategory C] (X : C) (V : D)
    (h : Centralizes (F.obj X) V) : Centralizes X (R.obj V) := by
  apply (cancel_mono (leftFormula a X V).hom).mp
  rw [Category.id_comp]
  apply (a.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit,Adjunction.homEquiv_counit,F.map_comp,Category.assoc,
    leftFormula_counit]
  apply (cancel_epi (μ F X (R.obj V))).mp
  rw [μ_map_doubleBraiding_assoc,μ_δ_assoc,doubleBraiding_naturality_right]
  exact (congrArg (F.obj X ◁ a.counit.app V ≫ ·) h).trans (Category.comp_id _)

end

universe u
variable {k C D : Type*} [Field k] [IsAlgClosed k] [CharZero k]
  [Category.{u} C] [Category.{u} D] [BraidedFusionCategory k C] [BraidedFusionCategory k D]
  (s : SuperCenter k C) (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
  {R : D ⥤ C} (a : F ⊣ R)

include s a in
theorem trivial_rightAdjoint_unit : IsSumOfTensorUnits (R.obj (𝟙_ D)) := by
  let := SimpleClass.fintype k C
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  have tr (V : C) : Centralizes (R.obj (𝟙_ D)) V :=
    (centralizes_rightAdjoint a V _ (Centralizes.unit_left _).symm).symm
  apply (ClosedSimpleClasses.trivial_property (k := k) _).mp
  intro i ⟨f,n⟩
  let := mono_of_nonzero_from_simple n
  have h (V : C) : Centralizes i.rep V := by
    let := (tensorLeftAdjunction V (Vᘁ : C)).isRightAdjoint
    let : Mono (V ◁ f) := (tensorLeft V).map_mono f
    exact ((tr V).symm.of_mono_right f).symm
  rcases s.simple_iso_unit_or_odd i.rep h with p|e
  · exact i.of_rep.symm.trans (SimpleClass.of_eq_iff.mpr p)
  let e := e.some
  let J := s.F ⋙ F
  let g := LinearAdjunction.homEquiv k a (s.F.obj (SVec.oddLine k)) (𝟙_ D)
  have nz : g (e.inv ≫ f) ≠ 0 := by
    rw [ne_eq,map_eq_zero_iff g g.injective]
    exact fun t => n ((cancel_epi e.inv).mp (t.trans (Limits.comp_zero).symm))
  let : Simple (J.obj (SVec.oddLine k)) := ((SVec.oddLine_invertible k).map J).simple
  let z : J.obj (SVec.oddLine k) ⟶ 𝟙_ D := g (e.inv ≫ f)
  let : IsIso z := (isIso_iff_nonzero z).mpr nz
  let j := asIso z
  exact False.elim (SVec.oddLine_tensor_not_iso k J (𝟙_ D) (Centralizes.unit_left _).symm
    ⟨(ρ_ _) ≪≫ j⟩)

include s in
theorem full_of_superCenter : Nonempty F.FullyFaithful := by
  let := SimpleClass.fintype k C
  let j := (SemisimpleAdjoint.exists_rightAdjoint k F).choose_spec.some
  obtain ⟨n,⟨e⟩⟩ := trivial_rightAdjoint_unit s F j
  have t := (LinearAdjunction.homEquiv k j (𝟙_ C) (𝟙_ D)).trans
    ((Linear.homCongr k (Functor.Monoidal.εIso F).symm (Iso.refl _)))
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  have d := ((Linear.homCongr k (Iso.refl (𝟙_ C)) e).trans
    (homBiproductLinearEquiv k (𝟙_ C) (fun _ : Fin n => 𝟙_ C))).finrank_eq
  rw [t.finrank_eq,finrank_endomorphism_simple_eq_one k] at d
  have : n=1 := by simpa [Module.finrank_pi_fintype,finrank_endomorphism_simple_eq_one k] using d.symm
  subst n
  exact ⟨fullyFaithfulOfUnitIso k j (e ≪≫ biproductUniqueIso (fun _ : Fin 1 => 𝟙_ C)).symm⟩

end CatLib.TensorFunctor