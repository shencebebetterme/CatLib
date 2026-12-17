/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:13:08 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.IsingPair
public import CatLib.FusionCategory.Witt.ProductPositivity
public import CatLib.Modular.PositiveInvertible
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
public import CatLib.FusionCategory.Witt.LocalPositivity
public import CatLib.Models.Ising.Symbols

/-! # The diagonal boson and the fixed spin in a product of two Ising categories -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {r : RibbonStructure C}

theorem twist_iso {X Y : C} (e : X ≅ Y) {t : ℂ}
    (hy : r.θ.hom.app Y = t • 𝟙 Y) : r.θ.hom.app X = t • 𝟙 X := by
  apply (cancel_mono e.hom).mp
  erw [← show e.hom ≫ r.θ.hom.app Y = r.θ.hom.app X ≫ e.hom from r.θ.hom.naturality e.hom,
    hy, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

theorem fermion_twist (hr : PositiveRibbon r) {f : C} (hf : IsFermion f) :
    r.θ.hom.app f = (-1 : ℂ) • 𝟙 f := by
  let := hf.simple
  let := FusionCategory.simpleUnit (C := C) ℂ
  have hd : pivotalDimension ℂ r.toBraidingTwist.toPivotal f = 1 := by
    rw [← ribbonTrace_id_eq_pivotalDimension, hr.dimension_eq_fpDim,
      ← fusionFPDim_iso ℂ (SimpleClass.repOfIso f),
      fusionFPDim_rep_of_invertible ℂ (.of f) (hf.invertible.of_iso (SimpleClass.repOfIso f).symm),
      Complex.ofReal_one]
  have ht := pivotalTwist_of_self_braiding ℂ r.toBraidingTwist.toPivotal f hd (-1)
    (by simpa using hf.crossing)
  change (r.θ.hom.app f ≫ (drinfeldIso f).hom) ≫ (drinfeldIso f).inv = _ at ht
  rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id] at ht

theorem twist_pair {S T : C} (c : Centralizes S T) {a b : ℂ}
    (hx : r.θ.hom.app S = a • 𝟙 S) (hy : r.θ.hom.app T = b • 𝟙 T) :
    r.θ.hom.app (S ⊗ T) = (a*b) • 𝟙 _ := by
  rw [r.tensor, show (doubleBraiding S T).hom = 𝟙 _ from c, Category.id_comp, hx, hy]
  simp [MonoidalCategory.tensorHom_def, Linear.comp_smul, smul_smul, mul_comm]

end

/-- The part of the Ising product needed for the order-two algebra. -/
structure PairData (Z : Witt.Model ℂ) where
  f : Z.C
  g : Z.C
  S : Z.C
  hf : IsFermion f
  hg : IsFermion g
  central : Centralizes f g
  ne : ¬ Nonempty (f ⊗ g ≅ 𝟙_ Z.C)
  simple : Simple S
  fixed : Nonempty (S ⊗ (f ⊗ g) ≅ S)
  dim : fusionGlobalFPDim (C := Z.C) ℂ = 16
  r : RibbonStructure Z.C
  positive : PositiveRibbon r
  spin : r.θ.hom.app S = (Ising.ζ ^ 2) • 𝟙 S

variable {X Y Z : Witt.Model ℂ} {a b : ℂ}

/-- Form the diagonal boson from the two fermions. Only the product of
the two positive spin twists enters this construction. -/
def IsingFactor.pair (x : IsingFactor X a) (y : IsingFactor Y b)
    (p : Witt.Product X Y Z) (hab : a*b = Ising.ζ ^ 2) : PairData Z := by
  let pu := p.pseudoUnitary
    (pseudoUnitary_iff_positiveRibbon.mpr ⟨_,x.positive⟩)
    (pseudoUnitary_iff_positiveRibbon.mpr ⟨_,y.positive⟩)
  let r := (pseudoUnitary_iff_positiveRibbon.mp pu).choose
  have hr : PositiveRibbon r := (pseudoUnitary_iff_positiveRibbon.mp pu).choose_spec
  refine ⟨p.F.obj x.f, p.G.obj y.f, p.F.obj x.s ⊗ p.G.obj y.s, x.fermion.map p.F,
    y.fermion.map p.G, (p.centralizer _).mp (p.G.obj_mem_essImage y.f) x.f,
    p.ne_unit_of_fermions x.fermion y.fermion, ?_, ?_, ?_, r, hr, ?_⟩
  · let := x.simple
    let := y.simple
    let e := p.simplePairs.2 (.of x.s) (.of y.s) ≪≫
      asIso ((p.F.mapIso (SimpleClass.repOfIso x.s)).hom ⊗ₘ
        (p.G.mapIso (SimpleClass.repOfIso y.s)).hom)
    exact Simple.of_iso e.symm
  · let l := Functor.Monoidal.μIso p.F _ _ ≪≫ p.F.mapIso x.fixed.some
    let m := Functor.Monoidal.μIso p.G _ _ ≪≫ p.G.mapIso y.fixed.some
    let u : (p.F.obj x.s ⊗ p.G.obj y.s) ⊗ p.F.obj x.f ⊗ p.G.obj y.f ≅
        (p.F.obj x.s ⊗ p.F.obj x.f) ⊗ p.G.obj y.s ⊗ p.G.obj y.f :=
      ⟨tensorμ _ _ _ _, tensorδ _ _ _ _, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩
    exact ⟨u ≪≫ asIso (l.hom ⊗ₘ m.hom)⟩
  · rw [← p.globalFPDim, x.dim, y.dim]
    norm_num
  · rw [← hab]
    apply twist_pair ((p.centralizer _).mp (p.G.obj_mem_essImage y.s) x.s)
    · erw [← x.positive.map_app hr p.F p.ff, x.spin, p.F.map_smul, p.F.map_id]
      rfl
    · erw [← y.positive.map_app hr p.G p.gg, y.spin, p.G.map_smul, p.G.map_id]
      rfl

end CatLib.ModularHeight
