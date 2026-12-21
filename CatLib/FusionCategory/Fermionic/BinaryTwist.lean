/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:07:05 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.SplitClosures
public import CatLib.FusionCategory.Fermionic.ThetaExtension

/-! # Modular products and sectors whose twists square to the identity -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {B : SuperWitt.Model ℂ} {X Y Z : Witt.Model ℂ}

set_option synthInstance.maxSize 4096

theorem binary_twists (x : FermionicFour X 1) {r : RibbonStructure X.C} (hr : PositiveRibbon r)
    (i : SimpleClass X.C) : twistScalar ℂ r i ^ 2 = 1 := by
  let := SimpleClass.fintype ℂ X.C
  let := FusionCategory.simpleUnit (C := X.C) ℂ
  obtain ⟨s,hs,c⟩ := x.ribbon
  obtain ⟨V,hV⟩ := x.fermion
  let := hV.simple
  let f := SimpleClass.of V
  have hf : IsFermion f.rep := transport hV (SimpleClass.repOfIso V)
  by_cases h : i = f
  · subst i
    have a : twistScalar ℂ r f = -1 := smul_left_injective ℂ (id_nonzero f.rep)
      ((twistScalar_smul_id ℂ r f).trans (ModularHeight.fermion_twist hr hf))
    rw [a]
    norm_num
  by_cases u : i = fusionUnitClass ℂ
  · rw [u,twistScalar_vacuum,one_pow]
  rw [(off_lines_all (X := X) hr x.dim f hf).2 i u h,hr.charge_eq hs .refl,c,one_pow]

theorem binary_square (x : FermionicFour X 1) (p : Witt.Product X X Z)
    {s : RibbonStructure Z.C} (hs : PositiveRibbon s) (i : SimpleClass Z.C) :
    twistScalar ℂ s i ^ 2 = 1 := by
  let := SimpleClass.fintype ℂ X.C
  let := SimpleClass.fintype ℂ Z.C
  obtain ⟨r,hr,_⟩ := x.ribbon
  obtain ⟨⟨a,b⟩,rfl⟩ := p.simplePairs.1.surjective i
  rw [p.twist_at_pair a b _ (p.simplePairs.2 a b)
    (hr.map_twist hs p.F p.ff a) (hr.map_twist hs p.G p.gg b),
    mul_pow,binary_twists x hr a,binary_twists x hr b,one_mul]

/-- A full braided subcategory inherits the twist scalars and
Frobenius-Perron dimensions of its simples. -/
theorem inclusion_data (j : LinearBraidedEmbedding ℂ B.C X.C)
    {r : RibbonStructure B.C} {s : RibbonStructure X.C} (hr : PositiveRibbon r)
    (hs : PositiveRibbon s) (i : SimpleClass B.C) :
    ∃ a : SimpleClass X.C, twistScalar ℂ r i = twistScalar ℂ s a ∧
      fusionFPDim ℂ i.rep = fusionFPDim ℂ a.rep := by
  let := FusionImage.simple ℂ j.F j.ff i.rep
  let a := SimpleClass.of (j.F.obj i.rep)
  let e : a.rep ≅ j.F.obj i.rep := SimpleClass.repOfIso _
  refine ⟨a,?_,?_⟩
  · have h : e.hom ≫ s.θ.hom.app (j.F.obj i.rep) = s.θ.hom.app a.rep ≫ e.hom :=
      s.θ.hom.naturality e.hom
    rw [hr.map_twist hs j.F j.ff i,← twistScalar_smul_id ℂ s a] at h
    simp only [Linear.comp_smul,Category.comp_id,Linear.smul_comp] at h
    erw [Category.id_comp] at h
    have ne : e.hom ≠ 0 := fun z => id_nonzero a.rep (by rw [← e.hom_inv_id,z,zero_comp])
    exact smul_left_injective ℂ ne h
  rw [fusionFPDim_iso ℂ e,fusionFPDim_map ℂ j.F (fun U V => (Functor.Monoidal.μIso j.F U V).symm)
    (Functor.Monoidal.εIso j.F).symm]

end CatLib.Fermionic
