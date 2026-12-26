/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:00:06 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Four
public import CatLib.FusionCategory.Fermionic.Fiber

/-! # Factoring minimal extensions of split categories -/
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
variable {D E : Witt.Model ℂ}

theorem reflect_fermion (j : LinearBraidedEmbedding ℂ E.C X.C)
    {W : E.C} (h : IsFermion (j.F.obj W)) : IsFermion W := by
  refine ⟨⟨j.ff.preimageIso ((Functor.Monoidal.μIso j.F W W).symm ≪≫ h.square.some ≪≫
    Functor.Monoidal.εIso j.F)⟩,?_⟩
  apply j.ff.map_injective
  apply (cancel_epi (Functor.LaxMonoidal.μ j.F W W)).mp
  rw [Functor.LaxBraided.braided,h.crossing,Functor.map_neg,j.F.map_id,
    Preadditive.comp_neg,Preadditive.neg_comp,Category.id_comp,Category.comp_id]

/-- Recover the four-dimensional factor including the fermion. -/
theorem Extends.factor (h : Extends B X) (e : LinearBraidedEquivalence ℂ D.tensorSVec.C B.C) :
    ∃ E : Witt.Model ℂ, E.HasFermion ∧ fusionGlobalFPDim (C := E.C) ℂ = 4 ∧
      Nonempty (Witt.Product D E X) := by
  let := D.tensorSVec.fusion
  obtain ⟨i,hi⟩ := h
  let j := D.tensorSVecInclusion.trans
    ({ F := e.equiv.functor, ff := e.equiv.fullyFaithfulFunctor } : LinearBraidedEmbedding ℂ D.tensorSVec.C B.C)
  let a := j.trans i
  obtain ⟨E,b,test,p⟩ := complement (X := X) (Y := D) a
  have mem : b.F.essImage (i.F.obj (B.base.F.obj (SVec.oddLine ℂ))) :=
    (test _).mpr fun V => (i.centralizes _ _).mpr
      (((B.base.transparent _).mp (B.base.F.obj_mem_essImage _) (j.F.obj V)).symm)
  obtain ⟨W,⟨r⟩⟩ := mem
  refine ⟨E,⟨W,reflect_fermion b (Fermionic.transport ((oddLine.map B.base.F).map i.F) r)⟩,?_,
    ⟨{ F := a.F, G := b.F, brF := a.braided, ff := a.ff, gg := b.ff, centralizer := test }⟩⟩
  apply mul_left_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim ℂ D.C)))
  rw [p,← (SuperWitt.isMinimalExtension_iff i).mp hi,
    ← fusionGlobalFPDim_equivalence ℂ e.equiv,D.tensorSVec_fpDim]
  ring

open SuperWitt in
/-- The product of a modular category with any closure of sVec is a closure
of the corresponding split category. -/
theorem product_closure (e : LinearBraidedEquivalence ℂ D.tensorSVec.C B.C)
    (j : LinearBraidedEmbedding ℂ (SVec ℂ) E.C) (d : fusionGlobalFPDim (C := E.C) ℂ = 4) :
    Extends B (D.tensor E) := by
  let := (D.tensor E).fusion
  let := D.tensorSVec.fusion
  let p := D.tensorProduct E
  let := SimpleClass.fintype ℂ (D.tensor E).C
  let l := j.trans p.rightEmbedding
  let T := Complement.model l (D.tensor E).nd
  let := T.fusion
  let S := Complement.sub l
  let w : LinearBraidedEmbedding ℂ T.C (D.tensor E).C :=
    { F := S.property.ι, ff := S.property.fullyFaithfulι }
  let a : LinearBraidedEmbedding ℂ D.C T.C := p.leftEmbedding.restrict S.property (fun V =>
    (Complement.mem l _).mpr fun W => (p.centralizer _).mp (p.G.obj_mem_essImage (j.F.obj W)) V)
  have t : fusionGlobalFPDim (C := D.C) ℂ * 2 = fusionGlobalFPDim (C := T.C) ℂ := by
    have q := p.globalFPDim
    rw [d, ← Complement.fpDim l (D.tensor E).nd] at q
    change fusionGlobalFPDim (C := D.C) ℂ * 4 = 2 * fusionGlobalFPDim (C := T.C) ℂ at q
    linarith
  obtain ⟨f⟩ := half_equivalence (D := D) (B := T) a t
  let b := e.symm.trans f
  let i := ({ F := b.equiv.functor, ff := b.equiv.fullyFaithfulFunctor } :
    LinearBraidedEmbedding ℂ B.C T.C).trans w
  exact ⟨i,(isMinimalExtension_iff i).mpr (by
    rw [fusionGlobalFPDim_equivalence ℂ b.equiv]
    exact Complement.fpDim l (D.tensor E).nd)⟩

end CatLib.Fermionic
