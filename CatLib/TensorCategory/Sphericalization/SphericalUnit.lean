/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Sphericalization.SignedTrace
public import CatLib.TensorCategory.Sphericalization.SphericalTrace

/-! # Unit normalization and the one-dimensional duality channel -/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib
namespace CatLib

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
    {δ : 𝟭 C ≅ doubleDual C ⋙ doubleDual C}

set_option backward.isDefEq.respectTransparency false

/-- A normalized lift is transported along an isomorphism by naturality of the fourth duality. -/
def NormalizedLift.transport {X Y : C} (s : NormalizedLift X (δ.app X)) (e : X ≅ Y) :
    NormalizedLift Y (δ.app Y) := by
  let F := doubleDual C
  refine ⟨e.symm ≪≫ s.1 ≪≫ F.mapIso e, ?_⟩
  change (e.inv ≫ s.1.hom ≫ F.map e.hom) ≫ F.map (e.inv ≫ s.1.hom ≫ F.map e.hom) = δ.hom.app Y
  simp only [F.map_comp, Category.assoc, ← F.map_comp_assoc e.hom e.inv, Iso.hom_inv_id, F.map_id, Category.id_comp]
  rw [← Category.assoc s.1.hom, show s.1.hom ≫ F.map s.1.hom = δ.hom.app X from s.2,
    ← show e.hom ≫ δ.hom.app Y = δ.hom.app X ≫ F.map (F.map e.hom) from δ.hom.naturality e.hom]
  simp

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] in
theorem NormalizedLift.transport_intertwines {X Y : C} (s : NormalizedLift X (δ.app X)) (e : X ≅ Y) :
    e.hom ≫ (s.transport e).1.hom = s.1.hom ≫ (doubleDual C).map e.hom := by
  change e.hom ≫ e.inv ≫ _ = _
  simp

theorem NormalizedLift.dimension_transport {X Y : C} (s : NormalizedLift X (δ.app X)) (e : X ≅ Y) :
    quantumDimension ℂ (s.transport e).1.hom = quantumDimension ℂ s.1.hom :=
  (FusionCenter.quantumDimension_conjugate ℂ e _ _ (s.transport_intertwines e)).symm

theorem NormalizedLift.dimension_opposite {X : C} (s : NormalizedLift X (δ.app X)) :
    quantumDimension ℂ s.opposite.1.hom = -quantumDimension ℂ s.1.hom := by
  unfold quantumDimension
  rw [normalizedLift_opposite_trace, map_neg]

theorem NormalizedLift.dimension_ne_zero {X : C} [Simple X] (s : NormalizedLift X (δ.app X)) :
    quantumDimension ℂ s.1.hom ≠ 0 := fun h => simple_leftQuantumTrace_ne_zero ℂ X s.1
      ((map_eq_zero_iff (TensorCategory.unitEndEquiv (C := C) (k := ℂ)).symm
        (TensorCategory.unitEndEquiv (C := C) (k := ℂ)).symm.injective).mp h)

/-- The two signs over a simple object are distinguished by their actual quantum dimensions. -/
theorem NormalizedLift.eq_of_dimension_eq {X : C} [Simple X] (s t : NormalizedLift X (δ.app X))
    (h : quantumDimension ℂ t.1.hom = quantumDimension ℂ s.1.hom) : t = s := by
  rcases s.eq_or_opposite t with he | rfl
  · exact he
  · rw [s.dimension_opposite] at h
    exact False.elim (s.dimension_ne_zero (by linear_combination -(1/2 : ℂ) * h))

variable (hδ : FourthDualTensorCompatible δ) (s : ∀ i : SimpleClass C, NormalizedLift i.rep (δ.app i.rep))

include hδ in
/-- For every monoidal fourth duality, one of the two signs over the tensor unit has dimension one. -/
theorem unit_lift_dimension_sign :
    let e := fusionUnitClass (C := C) ℂ
    quantumDimension ℂ (s e).1.hom = 1 ∨ quantumDimension ℂ (s e).opposite.1.hom = 1 := by
  intro e
  let m := (whiskerRightIso (fusionUnitClassRepIso (C := C) ℂ) e.rep ≪≫ λ_ e.rep).symm
  let t := (s e).tensor hδ (s e)
  let u := (s e).transport m
  have : Simple (e.rep ⊗ e.rep) := Simple.of_iso m.symm
  let d := quantumDimension ℂ (s e).1.hom
  have hn : d ≠ 0 := (s e).dimension_ne_zero
  have hm : quantumDimension ℂ t.1.hom = d * d := quantumDimension_tensor ℂ _ _
  have hu : quantumDimension ℂ u.1.hom = d := (s e).dimension_transport m
  rcases u.eq_or_opposite t with ht | ht
  · left
    rw [ht, hu] at hm
    apply mul_left_cancel₀ hn
    simpa using hm.symm
  · right
    rw [ht, u.dimension_opposite, hu] at hm
    rw [NormalizedLift.dimension_opposite]
    have hd : d = -1 := mul_left_cancel₀ hn (by simpa using hm.symm)
    change -d = 1
    simp [hd]

include hδ in
/-- Changing only the sign at the unit normalizes its dimension. -/
theorem exists_unit_normalized_lifts :
    ∃ s' : ∀ i : SimpleClass C, NormalizedLift i.rep (δ.app i.rep),
      quantumDimension ℂ (s' (fusionUnitClass ℂ)).1.hom = 1 ∧
      ∀ i ≠ fusionUnitClass ℂ, s' i = s i := by
  classical
  rcases unit_lift_dimension_sign hδ s with h | h
  · exact ⟨s, h, by simp⟩
  · refine ⟨fun i => if i = fusionUnitClass ℂ then (s i).opposite else s i, ?_, fun i hi => ite_eq_right hi⟩
    simpa only [ite_eq_left rfl, ite_true] using h

include hδ in
/-- All channels whose tensor product has a unit factor are positive once the unit has
dimension one. The underlying tensor product here is a simple object. -/
theorem unit_factor_channels (he : quantumDimension ℂ (s (fusionUnitClass ℂ)).1.hom = 1)
    (i j l : SimpleClass C) (hunit : i = fusionUnitClass ℂ ∨ j = fusionUnitClass ℂ)
    (a : l.rep ⟶ i.rep ⊗ j.rep) :
    a ≫ ((s i).tensor hδ (s j)).1.hom = (s l).1.hom ≫ (doubleDual C).map a := by
  by_cases ha : a = 0
  · have hz : (doubleDual C).map (0 : l.rep ⟶ i.rep ⊗ j.rep) = 0 := by
      simpa only [zero_smul] using doubleDual_map_smul (C := C) 0 (0 : l.rep ⟶ i.rep ⊗ j.rep)
    simp [ha, hz]
  let t := (s i).tensor hδ (s j)
  have hm : quantumDimension ℂ t.1.hom = quantumDimension ℂ (s i).1.hom * quantumDimension ℂ (s j).1.hom :=
    quantumDimension_tensor ℂ _ _
  obtain ⟨r, er, cr⟩ : ∃ r : SimpleClass C, Nonempty ((i.rep ⊗ j.rep) ≅ r.rep) ∧
      quantumDimension ℂ t.1.hom = quantumDimension ℂ (s r).1.hom := by
    rcases hunit with hi | hj
    · exact ⟨j, ⟨hi ▸ (whiskerRightIso (fusionUnitClassRepIso (C := C) ℂ) j.rep ≪≫ λ_ j.rep)⟩,
        by rw [hm, show quantumDimension ℂ (s i).1.hom = 1 from hi ▸ he, one_mul]⟩
    · exact ⟨i, ⟨hj ▸ (whiskerLeftIso i.rep (fusionUnitClassRepIso (C := C) ℂ) ≪≫ ρ_ i.rep)⟩,
        by rw [hm, show quantumDimension ℂ (s j).1.hom = 1 from hj ▸ he, mul_one]⟩
  obtain ⟨e⟩ := er
  have : Simple (i.rep ⊗ j.rep) := Simple.of_iso e
  have : IsIso a := (isIso_iff_nonzero a).mpr ha
  have hl : l = r := by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso a ≪≫ e⟩
  subst r
  have eqn : t = (s l).transport (asIso a) :=
    NormalizedLift.eq_of_dimension_eq _ _ (cr.trans ((s l).dimension_transport (asIso a)).symm)
  change a ≫ t.1.hom = _
  rw [eqn]
  exact (s l).transport_intertwines (asIso a)

/-- Both signs on a simple give exactly the same normalized tensor square.
Thus the sign on its one-dimensional unit summand is independent of that choice. -/
theorem NormalizedLift.tensor_square_eq {X : C} [Simple X]
    (u v : NormalizedLift X (δ.app X)) : v.tensor hδ v = u.tensor hδ u := by
  rcases u.eq_or_opposite v with rfl | rfl
  · rfl
  · apply Subtype.ext
    apply Iso.ext
    change (u.opposite.1.hom ⊗ₘ u.opposite.1.hom) ≫ _ = (u.1.hom ⊗ₘ u.1.hom) ≫ _
    apply congrArg (· ≫ _)
    rw [NormalizedLift.opposite_hom]
    simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, smul_smul, neg_mul_neg, mul_one, one_smul]

end CatLib
