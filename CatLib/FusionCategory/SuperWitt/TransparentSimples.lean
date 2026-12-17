/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:15:31 +08:00
-/
module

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

/-- A simple super vector space is an even or an odd line. -/
theorem SVec.simple_iso_unit_or_odd (V : SVec k) [Simple V] :
    Nonempty (V ≅ 𝟙_ (SVec k)) ∨ Nonempty (V ≅ oddLine k) := by
  let := SimpleClass.fintype k (SVec k)
  let := oddLine_simple k
  let := FusionCategory.simpleUnit (C := SVec k) k
  let a := SimpleClass.of (𝟙_ (SVec k))
  let b := SimpleClass.of (oddLine k)
  have distinct : a ≠ b := fun h => oddLine_not_unit k (SimpleClass.of_eq_iff.mp h.symm)
  have rank := rank_le_globalFPDim (C := SVec k) k
  rw [globalFPDim k] at rank
  have small : Fintype.card (SimpleClass (SVec k)) ≤ 2 := by exact_mod_cast rank
  have pair : ({a, b} : Finset _) = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by simpa [distinct] using small)
  have mem : SimpleClass.of V ∈ ({a, b} : Finset _) := pair ▸ Finset.mem_univ _
  rcases Finset.mem_insert.mp mem with h | h
  · exact Or.inl (SimpleClass.of_eq_iff.mp h)
  · exact Or.inr (SimpleClass.of_eq_iff.mp (Finset.mem_singleton.mp h))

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
