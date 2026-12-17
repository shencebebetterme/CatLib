/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:42:46 +08:00
-/
module

public import CatLib.RepresentationTheory.TracelessLieAction

/-! # Chevalley's theorem for split Lie representations (EGNO 4.12.1)

Take the joint image after subtracting the normalized traces. Its radical
acts trivially on the two factors, so the image is a finite-dimensional
semisimple Lie algebra. Weyl's theorem applies to the tensor product. Adding
back scalar operators does not change its invariant subspaces.
-/

@[expose] public section
namespace CatLib.RepresentationTheory
open LieModule LieAlgebra Module
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable (k L V W : Type*) [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [LieRingModule L W] [LieModule k L W] [FiniteDimensional k W]

section Transfer
variable (S : Type*) [LieRing S] [LieAlgebra k S] [FiniteDimensional k S]
    [LieRingModule S V] [LieModule k S V] [LieRingModule S W] [LieModule k S W]
    (π : L →ₗ⁅k⁆ S) (surj : Function.Surjective π)
    (hV : ∀ x, toEnd k S V (π x) = tracelessAction k L V x)
    (hW : ∀ x, toEnd k S W (π x) = tracelessAction k L W x)

include surj hV hW in
/-- Semisimplicity of the joint traceless image is sufficient for complete reducibility. -/
theorem chevalley_lie_of_traceless_image [IsSemisimple k S] :
    ComplementedLattice (LieSubmodule k L (V ⊗[k] W)) := by
  let t (x : L) := meanTrace k L V x + meanTrace k L W x
  have shift (x : L) (z : V ⊗[k] W) : ⁅π x,z⁆ = ⁅x,z⁆ - t x • z := by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [lie_add,hu,hv,lie_add,smul_add]; abel
    | tmul v w =>
      have left : ⁅π x,v⁆ = ⁅x,v⁆ - meanTrace k L V x • v := LinearMap.congr_fun (hV x) v
      have right : ⁅π x,w⁆ = ⁅x,w⁆ - meanTrace k L W x • w := LinearMap.congr_fun (hW x) w
      rw [TensorProduct.LieModule.lie_tmul_right, TensorProduct.LieModule.lie_tmul_right,
        left,right,TensorProduct.sub_tmul,TensorProduct.tmul_sub,
        ← TensorProduct.smul_tmul',TensorProduct.tmul_smul]
      unfold t
      rw [add_smul]
      abel
  constructor
  intro U
  let N : LieSubmodule k S (V ⊗[k] W) :=
    { toSubmodule := U.toSubmodule
      lie_mem := by
        intro y z hz
        obtain ⟨x,rfl⟩ := surj y
        rw [shift]
        exact U.toSubmodule.sub_mem (U.lie_mem hz) (U.toSubmodule.smul_mem _ hz) }
  have := LieTheory.weyl_complete_reducibility k S (V ⊗[k] W)
  obtain ⟨P,hP⟩ := exists_isCompl N
  let Q : LieSubmodule k L (V ⊗[k] W) :=
    { toSubmodule := P.toSubmodule
      lie_mem := by
        intro x z hz
        rw [← sub_add_cancel ⁅x,z⁆ (t x • z), ← shift]
        exact P.toSubmodule.add_mem (P.lie_mem hz) (P.toSubmodule.smul_mem _ hz) }
  have comp := LieSubmodule.isCompl_toSubmodule.mpr hP
  exact ⟨Q,LieSubmodule.isCompl_toSubmodule.mp comp⟩

end Transfer

variable [IsIrreducible k L V] [IsIrreducible k L W]
    [IsTriangularizable k L V] [IsTriangularizable k L W]

/-- EGNO 4.12.1 for arbitrary Lie algebras and irreducible modules with
split characteristic polynomials, in particular over algebraically closed fields.
No finite-dimensionality assumption on the Lie algebra is needed. -/
theorem chevalley_lie_of_triangularizable :
    ComplementedLattice (LieSubmodule k L (V ⊗[k] W)) := by
  let r := (tracelessAction k L V).prod (tracelessAction k L W)
  let S := r.range
  let π : L →ₗ⁅k⁆ S := r.rangeRestrict
  have surj : Function.Surjective π := r.surjective_rangeRestrict
  let f := (LieHom.fst k (End k V) (End k W)).comp S.incl
  let g := (LieHom.snd k (End k V) (End k W)).comp S.incl
  let : LieRingModule S V := LieRingModule.compLieHom V f
  let : LieModule k S V := LieModule.compLieHom V f
  let : LieRingModule S W := LieRingModule.compLieHom W g
  let : LieModule k S W := LieModule.compLieHom W g
  have hV (x : L) : toEnd k S V (π x) = tracelessAction k L V x := rfl
  have hW (x : L) : toEnd k S W (π x) = tracelessAction k L W x := rfl
  have : HasTrivialRadical k S := by
    rw [hasTrivialRadical_iff,LieSubmodule.eq_bot_iff]
    intro x hx
    have a := solvable_ideal_trivial_of_tracelessAction k L V S π surj hV
      (radical k S) ⟨x,hx⟩
    have b := solvable_ideal_trivial_of_tracelessAction k L W S π surj hW
      (radical k S) ⟨x,hx⟩
    exact Subtype.ext (Prod.ext a b)
  exact chevalley_lie_of_traceless_image k L V W S π surj hV hW

end CatLib.RepresentationTheory
