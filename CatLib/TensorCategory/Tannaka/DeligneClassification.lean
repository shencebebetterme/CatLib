/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:49:38 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.DeligneGeneral
public import CatLib.TensorCategory.Tannaka.PairUniqueness

/-! # Super-Tannakian classification in characteristic zero

EGNO 9.9.25 and 9.9.26, over an arbitrary algebraically closed field
of characteristic zero. The tensor involution correcting the symmetry
to a Tannakian one is the common lift of all super fiber functor parities.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Tannaka

universe w u v
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [FusionCategory k C] [SymmetricCategory C]

namespace Tannaka.IsSuperFiberFunctor
variable {F G : C ⥤ ModuleCat.{w} k} [F.Monoidal] [G.Monoidal]
    {z : TensorAut F} {t : TensorAut G}

/-- Every super fiber functor on a symmetric fusion category lifts its parity. -/
theorem lifts_over (h : IsSuperFiberFunctor F z) : LiftsParity z := by
  obtain ⟨p,hp⟩ := exists_tannakian_koszul k C
  exact fun X => ⟨p.app X, h.parity_of_koszul p hp X⟩

/-- EGNO 9.9.26(ii). The isomorphism of tensor functors respects the parity
operators, so it is a tensor isomorphism with values in super vector spaces. -/
theorem exists_evenIso (hF : IsSuperFiberFunctor F z) (hG : IsSuperFiberFunctor G t) :
    ∃ e : F ≅ G, e.hom.IsMonoidal ∧ ∀ X,
      z.asIso.hom.hom.app X ≫ e.hom.app X = e.hom.app X ≫ t.asIso.hom.hom.app X :=
  hF.exists_evenIso_of_lift hG hF.lifts_over

/-- EGNO 9.9.26(iii). The comparison of a given super fiber functor
with representations of its parity-marked automorphism group is an
equivalence, recovering the given functor on underlying vector spaces. -/
theorem reconstruct_over (h : IsSuperFiberFunctor F z) :
    ∃ (G : Type w) (_ : Group G), Finite G ∧
      ∃ (e : G ≃* TensorAut F) (u : G) (hu : ∀ g, g * u = u * g) (sq : u * u = 1),
        e u = z ∧
        letI : BraidedCategory (FDRep k G) := (representationSymmetry k u hu sq).toBraidedCategory
        ∃ E : LinearBraidedEquivalence k C (FDRep k G),
          E.equiv.functor ⋙ Action.forget (FGModuleCat k) G ⋙ (ModuleCat.isFG k).ι = F :=
  h.reconstruct_of_lift h.lifts_over (IsMultifusionCategory.semisimple (k := k))

end Tannaka.IsSuperFiberFunctor

variable (k C)

/-- EGNO 9.9.25. The pair is unique up to isomorphism by
`Tannaka.super_pair_unique`. The trivial parity is allowed. -/
theorem exists_super_rep_equivalence_over :
    ∃ (G : Type w) (_ : Group G), Finite G ∧
      ∃ (u : G) (hu : ∀ g, g * u = u * g) (sq : u * u = 1),
        letI : BraidedCategory (FDRep k G) := (representationSymmetry k u hu sq).toBraidedCategory
        Nonempty (LinearBraidedEquivalence k C (FDRep k G)) := by
  obtain ⟨F, m, z, hF⟩ := isSuperTannakian_of_symmetric_over k C
  obtain ⟨G,i,fin,_,u,hu,sq,_,E,_⟩ := hF.reconstruct_over
  exact ⟨G,i,fin,u,hu,sq,⟨E⟩⟩

end CatLib
