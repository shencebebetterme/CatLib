/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:01:40 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.DimensionClasses

/-! # Scalar automorphisms acting on tensor equivalence classes -/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable.Realization
open CategoryTheory TensorCategory
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {k : Type w} [Field k] [IsAlgClosed k] {n : ℕ} {t : FusionTable n}
    {unit dual} {h : t.Laws unit dual}

/-- Simultaneous conjugation of equivalent models, possibly in different universes. -/
theorem tensor_equivalent_conjugate (P : Realization.{u,v,w} k h) (Q : Realization k h) (σ : k ≃+* k)
    (e : IsTensorEquivalent k P.C Q.C) :
    IsTensorEquivalent k (P.conjugate σ).C (Q.conjugate σ).C := by
  obtain ⟨E,m,a,l⟩ := (isTensorEquivalent_iff k _ _).mp e
  exact (isTensorEquivalent_iff k _ _).mpr ⟨E,m,a,conjugate_linear σ E.functor⟩

theorem conjugate_trans (P : Realization k h) (σ τ : k ≃+* k) :
    (tensorSetoid k h).r ((P.conjugate σ).conjugate τ) (P.conjugate (σ.trans τ)) :=
  ⟨CategoryTheory.Equivalence.refl,⟨fun _ _ => rfl⟩,⟨inferInstance⟩⟩

/-- The scalar permutations form a group action. Composition applies the right
automorphism first. -/
def scalarAction (k : Type w) [Field k] [IsAlgClosed k] (h : t.Laws unit dual) :
    RingAut k →* Equiv.Perm (Quotient (tensorSetoid.{u,v,w} k h)) where
  toFun σ := onTensor σ
  map_one' := by
    ext x
    obtain ⟨P⟩ := x
    exact Quotient.sound (show (tensorSetoid k h).r (P.conjugate (RingEquiv.refl k)) P from
      ⟨CategoryTheory.Equivalence.refl,⟨fun _ _ => rfl⟩,⟨inferInstance⟩⟩)
  map_mul' σ τ := by
    ext x
    obtain ⟨P⟩ := x
    exact (Quotient.sound (conjugate_trans P τ σ)).symm

end CatLib.FusionTable.Realization
