/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:37:52 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.SpecializeDegrees
public import CatLib.FusionRing.ActionSpan

/-! # A full matrix quotient from a categorical simple -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent
open Module Function
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 410000

open CategoryTheory FiniteModuleRep

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (X : FiniteModuleRep k A) [Simple X]

theorem simple_invariant (W : Submodule k X.V) (s : ∀ a, ∀ x ∈ W, X.ρ a x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  let f : A →ₐ[k] End k W :=
    { toFun := fun a => (X.ρ a).restrict (s a)
      map_one' := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (map_one X.ρ) x.val)
      map_zero' := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (map_zero X.ρ) x.val)
      map_add' := fun a b => LinearMap.ext fun x =>
        Subtype.ext (LinearMap.congr_fun (map_add X.ρ a b) x.val)
      map_mul' := fun a b => LinearMap.ext fun x =>
        Subtype.ext (LinearMap.congr_fun (map_mul X.ρ a b) x.val)
      commutes' := fun c => LinearMap.ext fun x =>
        Subtype.ext (LinearMap.congr_fun (X.ρ.commutes c) x.val) }
  let Y : FiniteModuleRep k A := { V := ModuleCat.of k W, ρ := f }
  let j : Y ⟶ X := ⟨ModuleCat.ofHom W.subtype,fun _ _ => rfl⟩
  have : Mono j := (forget k A).mono_of_mono_map
    ((ModuleCat.mono_iff_injective _).mpr W.subtype_injective)
  by_cases e : j = 0
  · left
    apply bot_unique
    intro v hv
    exact (show j.hom.hom (⟨v,hv⟩ : W) = 0 by rw [e]; rfl)
  right
  have := isIso_of_mono_of_nonzero e
  apply top_unique
  intro v _
  have epi := (forget k A).map_epi j
  obtain ⟨x,hx⟩ := (ModuleCat.epi_iff_surjective _).mp epi v
  exact hx ▸ (show j.hom.hom x ∈ W from x.property)

theorem MatrixQuotient.of_object [IsAlgClosed k] :
    0 < finrank k X.V ∧ MatrixQuotient k A (finrank k X.V) := by
  have : Nontrivial X.V := by
    by_contra! u
    exact id_nonzero X (hom_ext (ModuleCat.hom_ext (LinearMap.ext fun x => Subsingleton.elim _ _)))
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis k X.V)
  refine ⟨finrank_pos,e.toAlgHom.comp X.ρ,?_⟩
  apply e.surjective.comp
  intro g
  have a := ActionSpan.dense X.ρ.toRingHom (simple_invariant X)
  exact (a.trans (Submodule.span_le.mpr
    (show Set.range X.ρ.toRingHom ⊆ LinearMap.range X.ρ.toLinearMap from fun _ h => h)))
    (Submodule.mem_top (x := g))

end CatLib.ScalarDescent
