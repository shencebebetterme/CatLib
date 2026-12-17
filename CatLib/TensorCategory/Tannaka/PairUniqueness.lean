/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:41:19 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.SuperUniqueness
public import CatLib.TensorCategory.Tannaka.RepresentationGroup

/-! # Uniqueness of the pair in super-Tannakian classification (EGNO 9.9.25)

The group of tensor automorphisms and its parity element identify any
presentation as `Rep(G,u)` with the intrinsic pair of a chosen super
fiber functor. This argument needs no existence theorem for the functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

universe w u v
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [FusionCategory k C] [SymmetricCategory C]
    {G H : Type w} [Group G] [Finite G] [Group H] [Finite H]

/-- The group of any presentation as `Rep(G,u)` identifies with the tensor
automorphisms of any super fiber functor, carrying `u` to parity. -/
theorem IsSuperFiberFunctor.equiv_of_rep {F : C ⥤ ModuleCat.{w} k} [F.Monoidal]
    {z : TensorAut F} (hF : IsSuperFiberFunctor F z)
    (u : G) (hu : ∀ g, g * u = u * g) (sq : u * u = 1)
    (E : letI : BraidedCategory (FDRep k G) := (representationSymmetry k u hu sq).toBraidedCategory
         LinearBraidedEquivalence k C (FDRep k G)) :
    ∃ e : G ≃* TensorAut F, e u = z := by
  let : BraidedCategory (FDRep k G) := (representationSymmetry k u hu sq).toBraidedCategory
  have hE := superFiberFunctor_of_rep (IsMultifusionCategory.semisimple (k := k)) u hu sq E
  obtain ⟨i, hi, even⟩ := hE.exists_evenIso_of_lift hF (actionAut_lifts E.equiv.functor u hu sq)
  obtain ⟨f, hf⟩ := exists_equiv_of_evenIso i even
  exact ⟨(actionAutEquiv E.equiv).trans f,
    (congrArg f (actionAutEquiv_apply E.equiv u)).trans hf⟩

/-- EGNO 9.9.25, uniqueness. Two presentations of a symmetric fusion
category as representations with parity give isomorphic pairs. -/
theorem super_pair_unique (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [FusionCategory k C] [SymmetricCategory C]
    (u : G) (hu : ∀ g, g * u = u * g) (sq : u * u = 1)
    (t : H) (ht : ∀ g, g * t = t * g) (sq' : t * t = 1)
    (E : letI : BraidedCategory (FDRep k G) := (representationSymmetry k u hu sq).toBraidedCategory
         LinearBraidedEquivalence k C (FDRep k G))
    (D : letI : BraidedCategory (FDRep k H) := (representationSymmetry k t ht sq').toBraidedCategory
         LinearBraidedEquivalence k C (FDRep k H)) :
    ∃ e : G ≃* H, e u = t := by
  let : BraidedCategory (FDRep k H) := (representationSymmetry k t ht sq').toBraidedCategory
  have hD := superFiberFunctor_of_rep (IsMultifusionCategory.semisimple (k := k)) t ht sq' D
  obtain ⟨f, hf⟩ := hD.equiv_of_rep u hu sq E
  refine ⟨f.trans (actionAutEquiv D.equiv).symm, ?_⟩
  exact (actionAutEquiv D.equiv).symm_apply_eq.mpr (hf.trans (actionAutEquiv_apply D.equiv t).symm)

end CatLib.Tannaka
