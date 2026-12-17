/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:11:23 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.IsingPair
public import CatLib.FusionCategory.Sphericalization.NegativeFiber
public import CatLib.FusionCategory.ModularHeight.LocalMonodromy

/-! # Splitting a fixed simple after an order-two condensation -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [FusionCategory ℂ C] [FusionCategory ℂ D]

/-- A quotient of two copies of a simple receiving a one-dimensional space
of maps from that simple is the simple itself. -/
theorem iso_of_double_quotient {X Y : C} [Simple X] (p : X ⊞ X ⟶ Y) [Epi p]
    (h : Module.finrank ℂ (X ⟶ Y) = 1) : Nonempty (Y ≅ X) := by
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ (X ⟶ Y) by omega)
  have m := mono_of_nonzero_from_simple hf
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one h hf (biprod.inl ≫ p)
  obtain ⟨d,hd⟩ := exists_smul_eq_of_finrank_eq_one h hf (biprod.inr ≫ p)
  have eq : biprod.desc (c • 𝟙 X) (d • 𝟙 X) ≫ f = p := by
    apply biprod.hom_ext' <;> simp [Linear.smul_comp, hc, hd]
  let := epi_of_epi_fac eq
  let := isIso_of_mono_of_epi f
  exact ⟨(asIso f).symm⟩

/-- Fixed-point splitting from a free-forgetful Hom formula. -/
theorem split_two (U : D ⥤ C) (X : C) [Simple X] (T : D)
    (e : U.obj T ≅ X ⊞ X)
    (dim : ∀ Y, Module.finrank ℂ (T ⟶ Y) = Module.finrank ℂ (X ⟶ U.obj Y)) :
    ∃ i j : SimpleClass D, i ≠ j ∧ Nonempty (U.obj i.rep ≅ X) ∧ Nonempty (U.obj j.rep ≅ X) := by
  let := SimpleClass.fintype ℂ D
  let m (i : SimpleClass D) := Module.finrank ℂ (T ⟶ i.rep)
  have two : ∑ i : SimpleClass D, m i * m i = 2 := by
    have eq := hom_finrank_map_eq_sum_simples ℂ (𝟭 D) T T
    change Module.finrank ℂ (T ⟶ T) = ∑ i : SimpleClass D,
      Module.finrank ℂ (i.rep ⟶ T) * m i at eq
    simp_rw [simple_hom_finrank_swap ℂ _ T] at eq
    rw [← eq, dim, (Linear.homCongr ℂ (Iso.refl X) e).finrank_eq,
      (NegativeFiber.biprodEquiv X X X).finrank_eq, Module.finrank_prod,
      finrank_endomorphism_simple_eq_one]
  have one (i : SimpleClass D) (hi : m i ≠ 0) : m i = 1 := by
    have le : m i * m i ≤ 2 := (Finset.single_le_sum
      (f := fun j => m j * m j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq two
    nlinarith [Nat.pos_of_ne_zero hi]
  have iso (i : SimpleClass D) (hi : m i ≠ 0) : Nonempty (U.obj i.rep ≅ X) := by
    obtain ⟨p,hp⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hi)
    let := epi_of_nonzero_to_simple hp
    let := FusionCategory.projective ℂ i.rep
    let : IsSplitEpi p := IsSplitEpi.mk' ⟨Projective.factorThru (𝟙 _) p,
      Projective.factorThru_comp _ _⟩
    exact iso_of_double_quotient (e.inv ≫ U.map p) ((dim i.rep).symm.trans (one i hi))
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (two.trans_ne (by decide))
  have nz : m i ≠ 0 := fun h => hi (by simp [h])
  suffices ∃ j, i ≠ j ∧ m j ≠ 0 by
    obtain ⟨j,hij,hj⟩ := this
    exact ⟨i,j,hij,iso i nz,iso j hj⟩
  by_contra! h
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [h j hji.symm, zero_mul])
    (by simp), one i nz] at two
  contradiction

end

variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
local notation "D" => LocalModules A

include h in
/-- If the free local module on a simple has two copies as its carrier, the
simple lifts to two distinct local simples, each with the original carrier. -/
theorem split_local (S : C) [Simple S] (c : Centralizes S A) (e : S ⊗ A ≅ S ⊞ S) :
    ∃ i j : SimpleClass D, i ≠ j ∧ Nonempty (i.rep.obj.A ≅ S) ∧ Nonempty (j.rep.obj.A ≅ S) := by
  let := h.1.1
  let := RightModules.rigid ℂ A h.1.2
  let := RightModules.fusion ℂ A h
  let := LocalModules.braidedFusion ℂ A h
  let := (LocalModules.braidedFusion ℂ A h).rigid
  refine split_two (LocalModules.forget A) S (freeLocal A c) e ?_
  intro Y
  let J := (IsLocalModule A).ι
  let ff := Functor.FullyFaithful.ofFullyFaithful J
  let l := LinearEquiv.ofBijective (J.mapLinearMap ℂ) (ff.map_bijective (freeLocal A c) Y)
  exact l.finrank_eq.trans (LinearAdjunction.homEquiv ℂ (rightModuleMonad A).adj S Y.obj).finrank_eq.symm

end CatLib.ModularHeight
