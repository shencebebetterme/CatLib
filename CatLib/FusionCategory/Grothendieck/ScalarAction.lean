/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:01:40 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.DimensionClasses
public import CatLib.FusionCategory.Grothendieck.ModelScalarAction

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
    IsTensorEquivalent k (P.conjugate σ).C (Q.conjugate σ).C :=
  e.conjugateScalars σ

theorem conjugate_trans (P : Realization k h) (σ τ : k ≃+* k) :
    (tensorSetoid k h).r ((P.conjugate σ).conjugate τ) (P.conjugate (σ.trans τ)) :=
  (tensorSetoid_iff _ _).mpr ((⟨P.C⟩ : FusionModel k).conjugate_trans σ τ)

/-- The scalar permutations form a group action. Composition applies the right
automorphism first. -/
def scalarAction (k : Type w) [Field k] [IsAlgClosed k] (h : t.Laws unit dual) :
    RingAut k →* Equiv.Perm (Quotient (tensorSetoid.{u,v,w} k h)) where
  toFun σ := onTensor σ
  map_one' := by
    ext x
    apply (forgetTable k h).injective
    change forgetTable k h (onTensor (1 : RingAut k) x) = forgetTable k h x
    rw [forgetTable_onTensor, map_one]
    rfl
  map_mul' σ τ := by
    ext x
    apply (forgetTable k h).injective
    change forgetTable k h (onTensor (σ * τ) x) =
      forgetTable k h (onTensor σ (onTensor τ x))
    rw [forgetTable_onTensor, forgetTable_onTensor, forgetTable_onTensor, map_mul]
    rfl

/-- Restriction of the scalar action to any fixed fusion table. -/
theorem forgetTable_scalarAction (σ : RingAut k) (x : Quotient (tensorSetoid k h)) :
    forgetTable k h (scalarAction k h σ x) =
      FusionModel.scalarAction k σ (forgetTable k h x) :=
  forgetTable_onTensor σ x

end CatLib.FusionTable.Realization
