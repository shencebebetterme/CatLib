/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:01:28 +08:00
-/
module

public import CatLib.FusionCategory.Witt.AnisotropicProduct
public import CatLib.FusionCategory.Witt.CentralImages
public import CatLib.FusionCategory.BraidedEmbedding
public import CatLib.Classification.RankTwo.FibonacciBraided

/-! # Locating the smallest nontrivial simples in Fibonacci products

A simple of Perron dimension equal to the golden ratio in an iterated
product comes from one of the displayed factors. The certificate is a
braided embedding together with an isomorphism of objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt.FibonacciProduct
open CategoryTheory MonoidalCategory
open scoped goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {L : List (Model ℂ)} {X Y Z : Model ℂ}

/-- The selected simple is in the image of a displayed factor. -/
def FromFactor (L : List (Model ℂ)) (X : Model ℂ) (V : X.C) : Prop :=
  ∃ U ∈ L, ∃ (E : LinearBraidedEmbedding ℂ U.C X.C) (W : U.C),
    Simple W ∧ Nonempty (E.F.obj W ≅ V)

/-- Locate every nonunit simple of minimal possible dimension. -/
def Support (L : List (Model ℂ)) (X : Model ℂ) : Prop :=
  ∀ V : X.C, Simple V → ¬ Nonempty (V ≅ 𝟙_ X.C) →
    φ ≤ fusionFPDim ℂ V ∧ (fusionFPDim ℂ V = φ → FromFactor L X V)

theorem FromFactor.map {V : X.C} {W : Y.C} (h : FromFactor L X V)
    (F : LinearBraidedEmbedding ℂ X.C Y.C) (e : F.F.obj V ≅ W) :
    FromFactor L Y W := by
  obtain ⟨U,mem,E,T,s,⟨i⟩⟩ := h
  exact ⟨U,mem,E.trans F,T,s,⟨F.F.mapIso i ≪≫ e⟩⟩

theorem dim_map {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [FusionCategory ℂ D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] (V : C) :
    fusionFPDim ℂ (F.obj V) = fusionFPDim ℂ V :=
  fusionFPDim_map ℂ F (fun A B => (Functor.Monoidal.μIso F A B).symm)
    (Functor.Monoidal.εIso F).symm V

theorem Support.transfer (hx : Support L X) {V : X.C} [Simple V] {W : Z.C}
    (n : ¬ Nonempty (W ≅ 𝟙_ Z.C))
    (E : LinearBraidedEmbedding ℂ X.C Z.C) (e : W ≅ E.F.obj V) :
    φ ≤ fusionFPDim ℂ W ∧ (fusionFPDim ℂ W = φ → FromFactor L Z W) := by
  have nv : ¬ Nonempty (V ≅ 𝟙_ X.C) := by
    rintro ⟨a⟩
    exact n ⟨e ≪≫ E.F.mapIso a ≪≫ (Functor.Monoidal.εIso E.F).symm⟩
  obtain ⟨le,h⟩ := hx V inferInstance nv
  rw [fusionFPDim_iso ℂ e,dim_map]
  exact ⟨le,fun d => (h d).map E e.symm⟩

/-- Two nontrivial components have product dimension at least φ², strictly
larger than φ. Thus a minimal simple belongs to one of the two factors. -/
theorem Support.product (hx : Support L X) (hy : Support L Y) (p : Product X Y Z) :
    Support L Z := by
  intro V sv nv
  obtain ⟨l,⟨a⟩⟩ := SimpleClass.exists_iso_rep V sv
  obtain ⟨⟨i,j⟩,rfl⟩ := p.simplePairs.1.surjective l
  let e := a ≪≫ p.simplePairs.2 i j
  by_cases ni : Nonempty (i.rep ≅ 𝟙_ X.C)
  · obtain ⟨b⟩ := ni
    exact hy.transfer (V:=j.rep) nv {F := p.G, ff := p.gg}
      (e ≪≫ tensorIso (p.F.mapIso b ≪≫ (Functor.Monoidal.εIso p.F).symm) (Iso.refl _) ≪≫ λ_ _)
  by_cases nj : Nonempty (j.rep ≅ 𝟙_ Y.C)
  · obtain ⟨b⟩ := nj
    exact hx.transfer (V:=i.rep) nv {F := p.F, ff := p.ff}
      (e ≪≫ tensorIso (Iso.refl _) (p.G.mapIso b ≪≫ (Functor.Monoidal.εIso p.G).symm) ≪≫ ρ_ _)
  have lt : φ < fusionFPDim ℂ V := by
    rw [fusionFPDim_iso ℂ e,fusionFPDim_tensor,dim_map,dim_map]
    have li := (hx _ inferInstance ni).1
    have lj := (hy _ inferInstance nj).1
    exact (lt_mul_of_one_lt_right Real.goldenRatio_pos Real.one_lt_goldenRatio).trans_le
      (mul_le_mul li lj Real.goldenRatio_pos.le (Real.goldenRatio_pos.le.trans li))
  exact ⟨lt.le,fun q => (lt.ne' q).elim⟩

theorem support_unit (d : fusionGlobalFPDim (C:=X.C) ℂ = 1) : Support L X := by
  intro V s n
  let : Simple (𝟙_ X.C) := FusionCategory.simpleUnit ℂ
  have h := (fusionGlobalFPDim_eq_one_iff_unitClass ℂ).mp
    d (SimpleClass.of V)
  exact (n (SimpleClass.of_eq_iff.mp h)).elim

end CatLib.Witt.FibonacciProduct
