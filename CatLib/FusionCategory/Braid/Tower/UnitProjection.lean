/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:57:05 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.BlockUnit

/-! # Detecting a multiplicity-one unit channel on a block

If the twist separates the unit, one polynomial extracts both unit
projectors even when the two full sets of twist eigenvalues differ.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
    {A : C}

theorem interpolate_projection (r : RibbonStructure C) (c : ℂ) (i : SimpleClass C)
    (m : Module.finrank ℂ (i.rep ⟶ A) = 1)
    (sep : ∀ j, twistScalar ℂ r j = c ↔ j = i) (bs : List ℂ)
    (all : ∀ j, twistScalar ℂ r j ∈ bs) :
    ∃ u : Retract i.rep A, interpolate (r.θ.hom.app A) c bs = u.r ≫ u.i := by
  obtain ⟨u⟩ := (occurs_iff (Y:=A) (i:=i)).mpr (by rw [m]; decide)
  have n : u.i ≠ 0 := fun z => id_nonzero _ (by rw [← u.retract,z,zero_comp])
  refine ⟨u,?_⟩
  apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple (k:=ℂ) A)
  intro j f
  change f ≫ _ = f ≫ u.r ≫ u.i
  rw [interpolate_on f (eigen r f) bs (.inr (all j))]
  split_ifs with e
  · obtain rfl := (sep j).mp e
    obtain ⟨a,h⟩ := (finrank_eq_one_iff_of_nonzero' _ n).mp m f
    rw [← h,Linear.smul_comp,u.retract_assoc]
  have z : f ≫ u.r = 0 := by
    by_contra ne
    have := isIso_of_hom_simple ne
    apply e
    apply (sep j).mpr
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨asIso (f ≫ u.r)⟩
  rw [← assoc,z,zero_comp]

/-- The unit is a simple summand of multiplicity one and the only simple
of trivial twist. No choice of its inclusion is part of the hypothesis. -/
structure UnitLine (r : RibbonStructure C) (A : C) : Prop where
  rank : Module.finrank ℂ ((fusionUnitClass (C:=C) ℂ).rep ⟶ A) = 1
  isolated : ∀ i, twistScalar ℂ r i = 1 ↔ i = fusionUnitClass (C:=C) ℂ

variable {r : RibbonStructure C}

theorem UnitLine.projector (h : UnitLine r A) (bs : List ℂ)
    (all : ∀ j, twistScalar ℂ r j ∈ bs) :
    ∃ u : Retract (𝟙_ C) A, interpolate (r.θ.hom.app A) 1 bs = u.r ≫ u.i := by
  obtain ⟨u,q⟩ := interpolate_projection r 1 _ h.rank h.isolated bs all
  let e := fusionUnitClassRepIso (C:=C) ℂ
  refine ⟨e.symm.retract.trans u,?_⟩
  change _ = (u.r ≫ e.hom) ≫ e.inv ≫ u.i
  rw [q,assoc,Iso.hom_inv_id_assoc]

namespace Strands
variable {D : Type*} [Category.{0} D] [BraidedFusionCategory ℂ D]
    {X : C} {X' A' : D} [Simple X] [Simple X'] {p : Parameters} {σ : Shape}
    {s : Skein p X σ} {t : Skein p X' σ} {a : Strands s.system t.system A A'}

theorem Matches.anchored (tw : a.Matches (s.ribbon.θ.hom.app A) (t.ribbon.θ.hom.app A'))
    (l : UnitLine s.ribbon A) (r : UnitLine t.ribbon A') :
    ∃ (u : Retract (𝟙_ C) A) (v : Retract (𝟙_ D) A'), a.Anchored u v := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ D
  let bs := (Finset.univ.image (twistScalar ℂ s.ribbon) ∪
    Finset.univ.image (twistScalar ℂ t.ribbon)).toList
  obtain ⟨u,hu⟩ := l.projector bs (fun j => Finset.mem_toList.mpr
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
  obtain ⟨v,hv⟩ := r.projector bs (fun j => Finset.mem_toList.mpr
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
  refine ⟨u,v,?_⟩
  rw [Anchored,← hu,← hv]
  exact Matches.interpolate tw 1 bs

end Strands
end CatLib.BraidTower
