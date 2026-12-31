/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:33:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SubcoverTests
public import CatLib.FusionCategory.Frobenius.TransversePaths

/-! # A transverse circle need only close on the intermediate cover -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed.Loops

open Filter MvPolynomial
variable {α β J G Q N : Type} [Field N] [Algebra ℂ N] [Group G] [Group Q]
    {U : Ultrafilter α} {u : Ultrafilter β} {φ : N →+* Samples (U : Filter α) u}
    {ρ : G →* RingAut N} {d : G →* Q} {C : Subcover ℂ ρ d}
    {z : J → N} {v : J → C.L} {i : J}

theorem Transverse.subcover [Finite G]
    (T : Transverse φ z (X i) 1) (gal : Over ρ (fixedField ℂ z))
    (ind : AlgebraicIndependent ℂ z) (eq : ∀ j, C.i (v j) = z j)
    (loop : ∀ x : C.L, Loop (φ (C.i x))) :
    ∃ W, Divisor v (X i : MvPolynomial J ℂ) W ∧ Distinct C.τ W := by
  have t : Transverse (φ.comp C.i) v (X i) 1 := by
    constructor
    · rw [RingHom.comp_apply,C.eval eq]; exact T.monodromy
    · rw [RingHom.comp_apply,C.eval eq]; exact T.vanishing
    · intro a
      rw [ring,Subring.mem_comap,RingHom.comp_apply,C.eval eq]
      exact T.bounded _
    intro a n
    rw [RingHom.comp_apply,C.eval eq]
    exact T.leading a n
  obtain ⟨W,c⟩ := center (φ.comp C.i)
  have g := C.galois gal eq
  have fix : v i ∈ invariants (C.τ.comp (⊤ : Subgroup C.act.range).subtype) :=
    fun a => (g.fixed _).mpr (IntermediateField.subset_adjoin _ _ (mem_range_self _)) a.val
  have h := t.distinct c X_prime g (C.independent eq ind) (y := v i)
    (by rw [pow_one,aeval_X]) ⊤ fix loop
  refine ⟨W,t.divisor c X_prime,fun a r => ?_⟩
  apply congrArg (fun g : (⊤ : Subgroup C.act.range) => g.val) (h ⟨a,trivial⟩ _)
  exact fun x m => r x (bounded_iff.mpr (fun b => bounded_iff.mp m ⟨b,trivial⟩))

end Mixed.Loops

end CatLib.Frobenius.External.Companion.Specialization
