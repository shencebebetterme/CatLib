/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:45:20 +08:00
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # Extending a natural isomorphism from a family of generators -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- If every object is a quotient of a generator, an isomorphism on generators
extends as soon as the target functor is exact and the source functor sends
the presenting epimorphisms to epimorphisms. No additivity of G is used. -/
theorem isIso_of_generating_epis {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] {G H : C ⥤ D} [H.Additive]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H] (t : G ⟶ H)
    (gen : ∀ X, ∃ P, ∃ p : P ⟶ X, Epi p ∧ Epi (G.map p) ∧ IsIso (t.app P))
    (X : C) : IsIso (t.app X) := by
  obtain ⟨P,p,e,g,i⟩ := gen X
  obtain ⟨Q,q,d,_,j⟩ := gen (kernel p)
  let S := ShortComplex.kernelSequence p
  have s : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p)
    (inferInstanceAs (Mono (kernel.ι p))) e
  have m := s.map_of_exact H
  have z : H.map (kernel.ι p) ≫ inv (t.app P) ≫ G.map p = 0 := by
    apply (cancel_epi (H.map q)).mp
    apply (cancel_epi (t.app Q)).mp
    rw [← Category.assoc (H.map q),← H.map_comp,← t.naturality_assoc,IsIso.hom_inv_id_assoc,
      ← G.map_comp,Category.assoc,kernel.condition,comp_zero,comp_zero,comp_zero]
    have hz : G.map (0 : Q ⟶ P) = 0 := by
      apply (cancel_mono (t.app P)).mp
      rw [t.naturality,H.map_zero,comp_zero,zero_comp]
    have eq := G.map_comp (0 : Q ⟶ P) p
    simpa [hz] using eq
  obtain ⟨v,hv⟩ := CokernelCofork.IsColimit.desc' m.gIsCokernel (inv (t.app P) ≫ G.map p) z
  change H.map p ≫ v = _ at hv
  refine ⟨v,(cancel_epi (G.map p)).mp ?_,(cancel_epi (H.map p)).mp ?_⟩
  · rw [t.naturality_assoc,hv,IsIso.hom_inv_id_assoc,Category.comp_id]
  · rw [← Category.assoc,hv,Category.assoc,t.naturality,IsIso.inv_hom_id_assoc,Category.comp_id]

end CatLib
