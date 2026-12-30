/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:32:55 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GaloisConjugate
public import CatLib.FusionCategory.Grothendieck.RealizationClasses
public import CatLib.TensorCategory.Functor.Equivalence.Properties

/-!
# Scalar action on unmarked fusion categories

A simultaneous change of scalars preserves and reflects tensor equivalence.
The resulting action on tensor classes requires neither a chosen fusion
table nor algebraic closure of the ground field.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts
universe u v w
variable {k : Type w} [Field k]

/-- Change both scalar actions along the same automorphism. -/
theorem TensorCategory.IsTensorEquivalent.conjugateScalars
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    (e : IsTensorEquivalent k C D) (σ : k ≃+* k) :
    letI := FusionCategory.conjugate (C := C) σ
    letI := FusionCategory.conjugate (C := D) σ
    IsTensorEquivalent k C D := by
  obtain ⟨E,m,a,l⟩ := (isTensorEquivalent_iff k _ _).mp e
  have lin := conjugate_linear σ E.functor
  let := FusionCategory.conjugate (C := C) σ
  let := FusionCategory.conjugate (C := D) σ
  exact (isTensorEquivalent_iff k _ _).mpr ⟨E,m,a,lin⟩

/-- Scalar conjugation preserves the center criterion for categorical
Morita equivalence. It acts on both underlying categories at once. -/
theorem HaveEquivalentCenters.conjugateScalars
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    (h : HaveEquivalentCenters k C D) (σ : k ≃+* k) :
    letI := FusionCategory.conjugate (C := C) σ
    letI := FusionCategory.conjugate (C := D) σ
    HaveEquivalentCenters k C D := by
  obtain ⟨E,b,l⟩ := h
  refine ⟨E,b,?_⟩
  intro X Y a f g t eq
  exact l X Y (σ.symm a) f g t eq

namespace FusionModel

/-- The underlying category and tensor product stay fixed. -/
def conjugate (P : FusionModel k) (σ : k ≃+* k) : FusionModel k := by
  letI := FusionCategory.conjugate (C := P.carrier) σ
  exact ⟨P.carrier⟩

variable (P : FusionModel.{u,v,w} k)

theorem conjugate_refl :
    IsTensorEquivalent k (P.conjugate (RingEquiv.refl k)).carrier P.carrier :=
  (isTensorEquivalent_iff k _ _).mpr ⟨CategoryTheory.Equivalence.refl,
    inferInstanceAs (𝟭 P.carrier).Monoidal, inferInstanceAs (𝟭 P.carrier).Additive,
    ⟨fun _ _ => rfl⟩⟩

theorem conjugate_trans (σ τ : k ≃+* k) :
    IsTensorEquivalent k ((P.conjugate σ).conjugate τ).carrier
      (P.conjugate (σ.trans τ)).carrier :=
  (isTensorEquivalent_iff k _ _).mpr ⟨CategoryTheory.Equivalence.refl,
    inferInstanceAs (𝟭 P.carrier).Monoidal, inferInstanceAs (𝟭 P.carrier).Additive,
    ⟨fun _ _ => rfl⟩⟩

theorem conjugate_symm (σ : k ≃+* k) :
    IsTensorEquivalent k ((P.conjugate σ).conjugate σ.symm).carrier P.carrier := by
  refine (P.conjugate_trans σ σ.symm).trans ?_
  rw [RingEquiv.self_trans_symm]
  exact P.conjugate_refl

theorem conjugate_tensor_iff (Q : FusionModel k) (σ : k ≃+* k) :
    IsTensorEquivalent k (P.conjugate σ).carrier (Q.conjugate σ).carrier ↔
      IsTensorEquivalent k P.carrier Q.carrier := by
  refine ⟨fun e => ?_, fun e => e.conjugateScalars σ⟩
  have f : IsTensorEquivalent k ((P.conjugate σ).conjugate σ.symm).carrier
      ((Q.conjugate σ).conjugate σ.symm).carrier := e.conjugateScalars σ.symm
  exact (P.conjugate_symm σ).symm.trans (f.trans (Q.conjugate_symm σ))

/-- Membership in a Galois orbit of a tensor-invariant property does
not depend on the chosen base point of the orbit. -/
theorem exists_conjugate_conjugate_iff {F : Type*} [CommSemiring F] [Algebra F k]
    (W : FusionModel.{u,v,w} k → Prop)
    (stable : ∀ {A B}, IsTensorEquivalent k A.carrier B.carrier → (W A ↔ W B))
    (σ : k ≃ₐ[F] k) :
    (∃ τ : k ≃ₐ[F] k, W ((P.conjugate σ.toRingEquiv).conjugate τ.toRingEquiv)) ↔
      ∃ τ : k ≃ₐ[F] k, W (P.conjugate τ.toRingEquiv) := by
  refine (Equiv.mulRight σ).exists_congr ?_
  intro τ
  exact stable (P.conjugate_trans σ.toRingEquiv τ.toRingEquiv)

theorem tensorSetoid_iff (Q : FusionModel.{u,v,w} k) :
    (tensorSetoid k).r P Q ↔ IsTensorEquivalent k P.carrier Q.carrier :=
  tensorFamilySetoid_iff k (fun M : FusionModel.{u,v,w} k => M.carrier) P Q

/-- Scalar automorphisms act on tensor equivalence classes of all fusion
categories over the field. -/
def scalarAction (k : Type w) [Field k] :
    RingAut k →* Equiv.Perm (Quotient (tensorSetoid.{u,v,w} k)) where
  toFun σ :=
    { toFun := Quotient.map (fun P => P.conjugate σ) fun P Q h =>
        (tensorSetoid_iff _ _).mpr ((P.conjugate_tensor_iff Q σ).mpr
          ((P.tensorSetoid_iff Q).mp h))
      invFun := Quotient.map (fun P => P.conjugate σ.symm) fun P Q h =>
        (tensorSetoid_iff _ _).mpr ((P.conjugate_tensor_iff Q σ.symm).mpr
          ((P.tensorSetoid_iff Q).mp h))
      left_inv := by
        rintro ⟨P⟩
        exact Quotient.sound ((tensorSetoid_iff _ _).mpr (P.conjugate_symm σ))
      right_inv := by
        rintro ⟨P⟩
        exact Quotient.sound ((tensorSetoid_iff _ _).mpr (P.conjugate_symm σ.symm)) }
  map_one' := by
    ext x
    obtain ⟨P⟩ := x
    exact Quotient.sound ((tensorSetoid_iff _ _).mpr P.conjugate_refl)
  map_mul' σ τ := by
    ext x
    obtain ⟨P⟩ := x
    exact Quotient.sound ((tensorSetoid_iff _ _).mpr (P.conjugate_trans τ σ).symm)

theorem scalarAction_mk (σ : RingAut k) :
    scalarAction k σ (Quotient.mk (tensorSetoid k) P) =
      Quotient.mk (tensorSetoid k) (P.conjugate σ) := rfl

end FusionModel
end CatLib
