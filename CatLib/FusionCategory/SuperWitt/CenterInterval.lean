/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:13:08 +08:00
-/
module

public import CatLib.FusionCategory.BraidedInclusion
public import CatLib.FusionCategory.Grading.PointedRadical
public import CatLib.FusionCategory.MugerIntersection
public import CatLib.FusionCategory.SuperWitt.BaseChange
public import CatLib.FusionCategory.SuperWitt.OddLineLabels
public import CatLib.FusionCategory.SuperWitt.TransparentSimples

/-
Adapted from CatLib.FusionCategory.SuperWitt.Simple.Piece.
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:05:52 +08:00
-/

/-! # Adjoining the transparent fermion to a nondegenerate subcategory

In a slightly degenerate braided fusion category the symmetric center
is an atom. Adjoining it to any nondegenerate fusion subcategory gives
a concrete braided model of scalar extension by super vector spaces.
No anisotropy or Tannakian exclusion is used.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1400000

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] (X : Model k)
local notation "Sub" => ClosedSimpleClasses k X.C
local notation "E" => centralizer (⊤ : Sub)
local notation "P" => ClosedSimpleClasses.invertibles k X.C
variable {S : ClosedSimpleClasses k X.C}

theorem center_le_pointed : E ≤ P := by
  rw [X.transparent_eq]
  intro i h
  rcases X.base.simple_iso_unit_or_odd i.rep ((X.base.transparent _).mp h) with u|o
  · exact isTensorInvertible_unit.of_iso u.some.symm
  exact ((SVec.oddLine_invertible k).map X.base.F).of_iso o.some.symm

theorem base_mem_of_le (h : E ≤ S) (V : SVec k) : S.property (X.base.F.obj V) := by
  rw [X.transparent_eq] at h
  exact (property_le_iff ..).mpr h _ ((FusionImage.property ..).mpr (X.base.F.obj_mem_essImage V))

theorem Model.fpDim_center [Fintype (SimpleClass X.C)] : (E).fpDim = 2 := by
  let := SimpleClass.fintype k (SVec k)
  rw [X.transparent_eq,FusionImage.fpDim,SVec.globalFPDim]

/-- In slightly degenerate categories the only nontrivial transparent
fusion subcategory is the symmetric center itself. -/
theorem Model.center_isAtom :
    IsAtom (⊤ : ClosedSimpleClasses k X.C).centralizer := by
  let := SimpleClass.fintype k X.C
  refine ⟨fun h => ?_,fun {T} lt => ?_⟩
  · have d := X.fpDim_center
    rw [h,bottom_eq_trivial,fpDim_trivial] at d
    norm_num at d
  apply le_bot_iff.mp
  rw [bottom_eq_trivial]
  intro i hi
  let := FusionCategory.simpleUnit (C := X.C) k
  rcases X.base.simple_iso_unit_or_odd i.rep (fun V => lt.le hi V (by simp)) with u|o
  · exact i.of_rep.symm.trans (SimpleClass.of_eq_iff.mpr u)
  exfalso
  apply lt.not_ge
  intro j hj
  rcases X.base.simple_iso_unit_or_odd j.rep (fun V => hj V (by simp)) with u|q
  · exact trivial_le T (show j ∈ ClosedSimpleClasses.trivial k from j.of_rep.symm.trans (SimpleClass.of_eq_iff.mpr u))
  have eq : j = i := j.of_rep.symm.trans
    ((SimpleClass.of_eq_iff.mpr ⟨q.some ≪≫ o.some.symm⟩).trans i.of_rep)
  exact eq ▸ hi

variable [Fintype (SimpleClass X.C)]

/-- The internal centralizer of a nondegenerate fusion subcategory
in its join with the symmetric center. -/
theorem saturation_centralizer (nd : IsMugerNondegenerate S.Category) :
    (S ⊔ E) ⊓ S.centralizer = E := by
  rw [sup_comm,inf_comm,inf_sup_of_le _ _ _ (centralizer_antitone le_top),
    inf_comm S.centralizer,(nondegenerate_iff_inf_centralizer S).mp nd]
  exact sup_eq_left.mpr (trivial_le _)

/-- Tensoring with the ambient copy of super vector spaces identifies
the scalar extension of `S` with its saturation `S ⊔ E`. -/
def Model.saturationEquivalence (nd : IsMugerNondegenerate S.Category) :
    LinearBraidedEquivalence k (Witt.ofCategory k S.Category nd).tensorSVec.C
      (S ⊔ E).Category := by
  let T := S ⊔ E
  let := BraidedFusionCategory.ofExisting k S.Category
  let := BraidedFusionCategory.ofExisting k T.Category
  have b : E ≤ T := le_sup_right
  let j := X.base.toLinearBraidedEmbedding.restrict T.property (base_mem_of_le X b)
  let i := braidedInclusion (show S ≤ T from le_sup_left)
  refine FusionImage.braidedEquivalence k i.F j.F i.ff j.ff (fun W => ?_) nd
  have h := braidedInclusion_centralizer (show S ≤ T from le_sup_left) W
  rw [braidedInclusion_mem,saturation_centralizer X nd] at h
  have mem (V : X.C) : (E).property V ↔ X.base.F.essImage V := by
    rw [X.transparent_eq,FusionImage.property]
  exact (X.base.toLinearBraidedEmbedding.restrict_essImage T.property (base_mem_of_le X b) W).trans
    ((mem W.obj).symm.trans h)

end CatLib.SuperWitt
