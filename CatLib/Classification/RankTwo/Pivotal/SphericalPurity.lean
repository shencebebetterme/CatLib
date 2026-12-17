/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleEquivalence

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankTwo.SphericalCover.Lifts

public import CatLib.TensorCategory.Sphericalization.SphericalChannels
public import CatLib.Classification.RankTwo.Obstructions
public import CatLib.FusionCategory.Dimension.RankTwo
public import CatLib.TensorCategory.Sphericalization.SphericalTrace

/-! # The sign choice after purity

The three-unit and mixed unit channels fix the sign of the unit lift. If one
of the sign multiplicities over X → X ⊗ X vanishes, replacing the lift of X
by its opposite when required makes every fusion channel positive.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib
namespace CatLib.RankTwo

private theorem one_sign_of_purity {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (h : Function.Involutive T)
    (hp : Module.finrank ℂ (T.eigenspace 1) = 0 ∨ Module.finrank ℂ (T.eigenspace (-1)) = 0) :
    ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ ∀ a, T a = z • a := by
  have dim := Submodule.finrank_add_eq_of_isCompl (signed_eigenspaces_isCompl T h)
  have all_vectors (z : ℂ) (hz : Module.finrank ℂ (T.eigenspace z) = Module.finrank ℂ V) :
      ∀ a, T a = z • a := by
    intro a
    apply Module.End.mem_eigenspace_iff.mp
    rw [Submodule.eq_top_of_finrank_eq hz]
    exact Submodule.mem_top
  rcases hp with hp | hp
  · exact ⟨-1, Or.inr rfl, all_vectors _ (by simpa [hp] using dim)⟩
  · exact ⟨1, Or.inl rfl, all_vectors _ (by simpa [hp] using dim)⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Positivity of the channels with a unit label. This includes the unit summand of
the tensor square of the nonunit simple. -/
def UnitChannelsPositive {δ : 𝟭 C ≅ doubleDual C ⋙ doubleDual C} (hδ : FourthDualTensorCompatible δ)
    (s : ∀ i : SimpleClass C, NormalizedLift i.rep (δ.app i.rep)) : Prop :=
  ∀ (i j l : SimpleClass C),
    i = fusionUnitClass ℂ ∨ j = fusionUnitClass ℂ ∨ l = fusionUnitClass ℂ →
    ∀ a : l.rep ⟶ i.rep ⊗ j.rep, a ≫ ((s i).tensor hδ (s j)).1.hom =
      (s l).1.hom ≫ (doubleDual C).map a

/-- If a sign is pure on the unique triple of nonunit labels, it can be chosen so
that the already positive unit channels and the nonunit channel are simultaneously positive. -/
theorem spherical_of_pure_nonunit_channel (h : Fintype.card (SimpleClass C) = 2)
    (δ : 𝟭 C ≅ doubleDual C ⋙ doubleDual C) (hδ : FourthDualTensorCompatible δ)
    (s : ∀ i : SimpleClass C, NormalizedLift i.rep (δ.app i.rep))
    (x : SimpleClass C) (hx : x ≠ fusionUnitClass ℂ)
    (unitChannels : UnitChannelsPositive hδ s)
    (pure : let T := channelOperator (s x) ((s x).tensor hδ (s x))
      Module.finrank ℂ (T.eigenspace 1) = 0 ∨ Module.finrank ℂ (T.eigenspace (-1)) = 0) :
    AdmitsSphericalStructure C := by
  classical
  let e := fusionUnitClass (C := C) ℂ
  let F := doubleDual C
  have only (i : SimpleClass C) (hi : i ≠ e) : i = x := by
    have card : (Finset.univ.erase e).card = 1 := by simp [Finset.card_erase_of_mem, h]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp card
    have alone (a : SimpleClass C) (ha : a ≠ e) : a = y := by
      have : a ∈ Finset.univ.erase e := by simp [ha]
      simpa [hy] using this
    exact (alone _ hi).trans (alone _ hx).symm
  obtain ⟨z, hz, hT⟩ := one_sign_of_purity _ (channelOperator_involutive (s x) ((s x).tensor hδ (s x))) pure
  let r (i : SimpleClass C) : ℂ := if i = x then z else 1
  have re : r e = 1 := ite_eq_right hx.symm
  have rx : r x = z := ite_eq_left rfl
  have zz : z * z = 1 := by rcases hz with rfl | rfl <;> norm_num
  let selected (i : SimpleClass C) := if r i = 1 then s i else (s i).opposite
  have hs (i : SimpleClass C) : (selected i).1.hom = r i • (s i).1.hom := by
    by_cases hr : r i = 1
    · simp [selected, hr]
    · have neg : r i = -1 := by
        by_cases hi : i = x
        · simpa only [r, ite_eq_left hi] using hz.resolve_left (fun z1 => hr (by simp [r, hi, z1]))
        · exact False.elim (hr (by simp [r, hi]))
      simp only [selected, ite_eq_right hr, NormalizedLift.opposite_hom, neg]
  obtain ⟨p, _, _⟩ := pivotal_of_simple_tensor_channels δ selected (fun i j l a => by
    let A := a ≫ ((s i).tensor hδ (s j)).1.hom
    let B := (s l).1.hom ≫ F.map a
    have reduce : (r i * r j) • A = r l • B := by
      by_cases ha : a = 0
      · have fzero : F.map (0 : l.rep ⟶ i.rep ⊗ j.rep) = 0 := by
          simpa only [zero_smul] using doubleDual_map_smul (C := C) 0 (0 : l.rep ⟶ i.rep ⊗ j.rep)
        simp [A, B, ha, fzero]
      by_cases hi : i = e
      · subst i
        have hl := SimpleClass.eq_of_nonzero_to_iso_rep
          (whiskerRightIso (fusionUnitClassRepIso (C := C) ℂ) j.rep ≪≫ λ_ j.rep) a ha
        rw [re, one_mul, congrArg r hl]
        exact congrArg (r j • ·) (unitChannels e j l (Or.inl rfl) a)
      by_cases hj : j = e
      · subst j
        have hl := SimpleClass.eq_of_nonzero_to_iso_rep
          (whiskerLeftIso i.rep (fusionUnitClassRepIso (C := C) ℂ) ≪≫ ρ_ i.rep) a ha
        rw [re, mul_one, congrArg r hl]
        exact congrArg (r i • ·) (unitChannels i e l (Or.inr (Or.inl rfl)) a)
      have hix := only i hi
      subst i
      have hjx := only j hj
      subst j
      rw [rx, zz, one_smul]
      by_cases hl : l = e
      · rw [congrArg r hl, re, one_smul]
        exact unitChannels x x l (Or.inr (Or.inr hl)) a
      have hlx := only l hl
      subst l
      rw [rx]
      have hA := hT a =≫ ((s x).tensor hδ (s x)).1.hom
      have hB : B = z • A := by
        change (((s x).1.hom ≫ F.map a ≫ _) ≫ _) = (z • a) ≫ _ at hA
        simpa [A, B, Category.assoc, Linear.smul_comp] using hA
      rw [hB, smul_smul, zz, one_smul]
    rw [hs, hs, hs]
    have scalarTensor : (r i • (s i).1.hom ⊗ₘ r j • (s j).1.hom) =
        (r i * r j) • ((s i).1.hom ⊗ₘ (s j).1.hom) := by
      simp [MonoidalCategory.tensorHom_def, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]
    rw [scalarTensor, Linear.smul_comp, Linear.comp_smul, Linear.smul_comp]
    exact reduce)
  exact ⟨p, pivotal_is_spherical ℂ h p⟩

/-- Proposition 2.1, from the signed dimension equation and ENO dimension divisibility.
The two integers in the equation are the dimensions of the eigenspaces on the actual
nonunit fusion channel. -/
theorem spherical_of_signed_dimension_quotient (h : Fintype.card (SimpleClass C) = 2)
    (δ : 𝟭 C ≅ doubleDual C ⋙ doubleDual C) (hδ : FourthDualTensorCompatible δ)
    (s : ∀ i : SimpleClass C, NormalizedLift i.rep (δ.app i.rep))
    (x : SimpleClass C) (hx : x ≠ fusionUnitClass ℂ) (hu : UnitChannelsPositive hδ s) :
    let T := channelOperator (s x) ((s x).tensor hδ (s x))
    let a := Module.finrank ℂ (T.eigenspace 1)
    let b := Module.finrank ℂ (T.eigenspace (-1))
    let d := (TensorCategory.unitEndEquiv (C := C) (k := ℂ)).symm (leftQuantumTrace (s x).1.hom)
    let u : ℂ := simpleDimension (fusionMultiplicity ℂ x.rep x.rep x.rep)
    d ^ 2 = 1 + ((a : ℂ) - b) * d →
    IsIntegral ℤ ((1 + d ^ 2) / (1 + u ^ 2)) → AdmitsSphericalStructure C := by
  intro T a b d u hd hq
  have hab : a + b = fusionMultiplicity ℂ x.rep x.rep x.rep :=
    signed_multiplicities_add (s x) ((s x).tensor hδ (s x))
  apply spherical_of_pure_nonunit_channel h δ hδ s x hx hu
  apply lift_purity a b d u hd _ hq
  rw [← Nat.cast_add, hab]
  dsimp only [u]
  exact_mod_cast simpleDimension_sq (fusionMultiplicity ℂ x.rep x.rep x.rep)

end CatLib.RankTwo
