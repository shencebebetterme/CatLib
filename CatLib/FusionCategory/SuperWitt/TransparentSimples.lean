/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:15:31 +08:00
-/
module
public import CatLib.Models.GradedVec.Scalar.SVecBridge

public import CatLib.FusionCategory.SuperWitt.Basic
public import CatLib.FusionCategory.SuperWitt.OddLineLabels
public import CatLib.FusionCategory.Pointed.Rank

/-! # The two transparent simple objects in a slightly degenerate category -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

omit [IsAlgClosed k] in
/-- A simple super vector space is an even or an odd line. -/
theorem SVec.simple_iso_unit_or_odd (V : SVec k) [Simple V] :
    Nonempty (V ≅ 𝟙_ (SVec k)) ∨ Nonempty (V ≅ oddLine k) := by
  let e := (TensorCategory.VecG.sVecEquivalence k).equiv
  have : Simple (e.inverse.obj V) := simple_obj e.inverse V
  rcases TensorCategory.VecG.iso_unit_or_fermionLine_of_simple (e.inverse.obj V) with
    ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
  · exact Or.inl ⟨(e.counitIso.app V).symm ≪≫ e.functor.mapIso i ≪≫
      (Functor.Monoidal.εIso e.functor).symm⟩
  · exact Or.inr ⟨(e.counitIso.app V).symm ≪≫ e.functor.mapIso i ≪≫
      TensorCategory.VecG.sVecOddIso k⟩

namespace SuperCenter
variable {k} {C : Type*} [Category* C] [BraidedFusionCategory k C] (s : SuperCenter k C)

/-- A transparent simple is the unit or the image of the odd line. -/
theorem simple_iso_unit_or_odd (X : C) [Simple X] (h : ∀ V, Centralizes X V) :
    Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ s.F.obj (SVec.oddLine k)) := by
  obtain ⟨V, ⟨e⟩⟩ := (s.transparent X).mpr h
  let : Simple (s.F.obj V) := Simple.of_iso e
  let L := LinearEquiv.ofBijective (s.F.mapLinearMap k (X := V) (Y := V)) (s.ff.map_bijective V V)
  let := (IsMultifusionCategory.semisimple (k := k) V).simple_of_end_finrank_one k
    (L.finrank_eq.trans (finrank_endomorphism_simple_eq_one k _))
  rcases SVec.simple_iso_unit_or_odd k V with j | j
  · exact Or.inl ⟨e.symm ≪≫ s.F.mapIso j.some ≪≫ (Functor.Monoidal.εIso s.F).symm⟩
  · exact Or.inr ⟨e.symm ≪≫ s.F.mapIso j.some⟩

include s in
/-- Above FP dimension two the image of sVec misses some simple object. -/
theorem exists_nontransparent_simple (large : 2 < fusionGlobalFPDim (C := C) k) :
    ∃ i : SimpleClass C, ¬ ∀ Y, Centralizes i.rep Y := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k (SVec k)
  let S := FusionImage.classes k s.F s.ff
  by_contra! all
  have top : S = ⊤ := top_unique (fun i _ => (s.transparent i.rep).mpr (all i))
  have eq := FusionImage.fpDim k s.F s.ff
  change S.fpDim = _ at eq
  rw [top, ClosedSimpleClasses.fpDim_top, SVec.globalFPDim] at eq
  exact large.ne' eq

end SuperCenter
end CatLib
