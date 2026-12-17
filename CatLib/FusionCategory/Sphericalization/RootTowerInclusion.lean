/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:22:56 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.RootHeight

/-! # Full tensor inclusions between cyclic root covers

For divisibility of indices the phase-order condition weakens, without changing
the pivotal pairs, intertwiners, or tensor products. The first term of the tower
is tensor equivalent to the sphericalization.
-/

@[expose] public section
noncomputable section
namespace CatLib.RootCover

open CategoryTheory MonoidalCategory FusionCenter IntrinsicSphericalization
open QuarterCover (phase phase_lift)
open scoped CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable {N M : ℕ} [NeZero N] [NeZero M]

variable (h : N ∣ M)

/-- Keep the pivotal pair and regard its phase as a root of higher order. -/
def inclusion : Cover C N ⥤ Cover C M where
  obj A := ⟨A.obj, A.lift, by
    obtain ⟨k,hk⟩ := h
    rw [hk, ← mul_assoc, pow_mul, A.order, one_pow]⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (inclusion C h).Faithful where map_injective f := f
instance : (inclusion C h).Full where map_surjective f := ⟨f,rfl⟩
instance : (inclusion C h).Additive where map_add := by intros; rfl
instance : (inclusion C h).Linear ℂ where map_smul := by intros; rfl

instance : (inclusion C h).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := by intros; simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl
    μIso_hom_natural_right := by intros; simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl
    associativity := by
      intros
      simp only [Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      rfl
    left_unitality := by
      intros
      simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp]
      rfl
    right_unitality := by
      intros
      simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp]
      rfl }

theorem inclusion_trans {L : ℕ} [NeZero L] (g : M ∣ L) :
    inclusion C h ⋙ inclusion C g = inclusion C (h.trans g) := rfl

theorem inclusion_id : inclusion C (dvd_refl N) = 𝟭 _ := rfl

/-- When the indices increase strictly, so do the ranks. -/
theorem inclusion_strict (lt : N < M) : ¬ (inclusion C h).EssSurj := by
  intro he
  let F := inclusion C h
  have : F.IsEquivalence := { }
  have eq := Nat.card_congr (SimpleClass.equivOfEquivalence F.asEquivalence)
  rw [rank, rank] at eq
  let : Nonempty (SimpleClass C) := ⟨fusionUnitClass ℂ⟩
  exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 2))
    (Nat.card_pos (α := SimpleClass C))).ne eq

/-- Embed the normalized lifts of the sphericalization in a root cover. -/
def normalizedFunctor (N : ℕ) [NeZero N] : BalancedCover.Cover C ⥤ Cover C N where
  obj := normalized N
  map f := ⟨f.1, f.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (normalizedFunctor C N).Faithful where
  map_injective h := Subtype.ext (congrArg Subtype.val h)
instance : (normalizedFunctor C N).Full where
  map_surjective f := ⟨⟨f.1, f.2⟩, Subtype.ext rfl⟩
instance : (normalizedFunctor C N).Additive where map_add := by intros; rfl
instance : (normalizedFunctor C N).Linear ℂ where map_smul := by intros; rfl

instance : (normalizedFunctor C N).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := isoMk (Iso.refl _) (by
      change 𝟙 (𝟙_ C) ≫ (BalancedCover.lift C (𝟙_ C)).1.hom =
        doubleDualUnit.hom ≫ (doubleDual C).map (𝟙 (𝟙_ C))
      simp [BalancedCover.lift_unit])
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := by intros; simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl
    μIso_hom_natural_right := by intros; simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl
    associativity := by
      intros
      simp only [Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      rfl
    left_unitality := by
      intro X
      apply Subtype.ext
      change (λ_ X.obj).hom = 𝟙 (𝟙_ C) ▷ X.obj ≫ 𝟙 _ ≫ (λ_ X.obj).hom
      simp
    right_unitality := by
      intro X
      apply Subtype.ext
      change (ρ_ X.obj).hom = X.obj ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X.obj).hom
      simp }

theorem normalized_inclusion :
    normalizedFunctor C N ⋙ inclusion C h = normalizedFunctor C M := rfl

/-- A lift of phase order two is normalized. -/
instance : (normalizedFunctor C 1).EssSurj where
  mem_essImage A := by
    have hs := A.order
    rw [mul_one, pow_two] at hs
    let j := BalancedCover.comparison (C := C)
    let B := SphericalCover.ofInvolution j A.obj (phase A.lift) (congrArg End.asHom hs)
    refine ⟨B, ⟨isoMk (Iso.refl _) ((hom_iff _).mpr ?_)⟩⟩
    change 𝟙 A.obj ≫ phase A.lift = SphericalCover.involution j B ≫ 𝟙 A.obj
    erw [Category.id_comp, Category.comp_id, SphericalCover.ofInvolution_involution]

instance : (normalizedFunctor C 1).IsEquivalence := { }

end CatLib.RootCover
