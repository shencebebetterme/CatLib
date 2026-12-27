/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:23:50 +08:00
-/
module

public import CatLib.ModularFunctor.IntrinsicSectors
public import CatLib.FusionCategory.Pointed.Rank

/-! # Spin sectors of a positive pointed modular category

A characteristic sublink selects the negatively graded colours. The
normalized scalar restricted to this choice is preserved under a matching
of the sublinks when the torsion pairing and the free rank agree.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor.GradedSurgery
open CategoryTheory MonoidalCategory Matrix FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
    {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ}

/-- Characteristic sublinks index exactly the allowed sign tuples. -/
def signEquiv (A : Matrix ι ι ℤ) :
    {s : Finset ι // IsCharacteristicSublink A s} ≃
      {y : ι → ℤˣ // IsCharacteristic A (-1) y} :=
  Equiv.subtypeEquiv sublinkEquiv (fun s => (sublink_characteristic_iff A s).symm)

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular ℂ) (hr : PositiveRibbon r)
    (pt : IsPointedTensorCategory (C := C))
    {f : C} (hs : Nonempty (f ⊗ f ≅ 𝟙_ C)) (hf : r.θ.hom.app f = (-1 : ℂ) • 𝟙 f)
    (D : ℂˣ) (hD : (D : ℂ) ^ 2 = Fintype.card (SimpleClass C))

/-- The choice of sublink specifies the signs and hence the restricted scalar. -/
def spinSector (A : Matrix ι ι ℤ) (s : Finset ι) : ℂ :=
  surgerySector r hm ((monodromyParity hs).grading ℂ) D A (sublinkEquiv s)

include hr pt hf hD in
/-- The comparison on characteristic sublinks. -/
theorem match_spin_of_isometry {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {φ : (ι → ℤ) →+ X} {ψ : (κ → ℤ) →+ Y}
    {l : AddCommGroup.torsion X →+ AddCommGroup.torsion X →+ AddCircle (1 : ℚ)}
    {l' : AddCommGroup.torsion Y →+ AddCommGroup.torsion Y →+ AddCircle (1 : ℚ)}
    (hA : A.IsSymm) (hB : B.IsSymm) (hφ : A.Presents φ) (hψ : B.Presents ψ)
    (hl : A.PresentsLinkingPairing φ l) (hl' : B.PresentsLinkingPairing ψ l')
    (hrk : Module.finrank ℤ X = Module.finrank ℤ Y)
    (p : AddCommGroup.torsion X ≃+ AddCommGroup.torsion Y)
    (h : ∀ x y, l' (p x) (p y) = l x y) :
    ∃ F : {s : Finset ι // IsCharacteristicSublink A s} ≃
        {t : Finset κ // IsCharacteristicSublink B t},
      ∀ s, spinSector r hm hs D A s.val = spinSector r hm hs D B (F s).val := by
  have hd (i : SimpleClass C) : ribbonSimpleDimensionOver ℂ r i = 1 := by
    rw [← ribbonTrace_id_eq_ribbonSimpleDimensionOver, hr.dimension,
      fusionFPDim_rep_of_invertible ℂ i (pt i.rep inferInstance), Complex.ofReal_one]
  have hδ : (D : ℂ) ^ 2 = ∑ i, ribbonSimpleDimensionOver ℂ r i ^ 2 := by simp [hd,hD]
  obtain ⟨F,hF⟩ := match_of_pointed_isometry r hm ((monodromyParity hs).grading ℂ) pt hd
    (show (-1 : ℤˣ) * -1 = 1 by decide)
    (monodromyParity.character_twist ℂ hs (r.isMugerNondegenerate_of_isModular ℂ hm) r hf)
    D hδ hA hB hφ hψ hl hl' hrk p h
  refine ⟨((signEquiv A).trans F).trans (signEquiv B).symm, fun s => ?_⟩
  have he := hF (signEquiv A s)
  rw [← (signEquiv B).apply_symm_apply (F (signEquiv A s))] at he
  exact he

end CatLib.ModularFunctor.GradedSurgery
