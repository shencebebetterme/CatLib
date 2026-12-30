/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:49:43 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.BraidedDimension
public import CatLib.FusionCategory.Grothendieck.BraidedMarking
public import CatLib.FusionCategory.Dimension.GaloisEquivalence

/-! # Global dimensions of Galois-stable classes over a fusion table

A class can carry additional data, such as a braiding. Equivariance of
the projection to tensor classes suffices to count the fiber with
positive dimensions. This works on any stable subfamily as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v w
variable {n : ℕ} {t : FusionTable n} {a d} {h : t.Laws a d}

namespace Realization

variable {X : Type*} (f : X → Quotient (tensorSetoid.{u,v} ℂ h))
    (move : (ℂ ≃+* ℂ) → Equiv.Perm X)
    (comm : ∀ σ x, f (move σ x) = onTensor σ (f x))
    (orbit : ∀ P : Realization.{u,v} ℂ h,
      ∃ σ : ℂ ≃ₐ[ℚ] ℂ, IsPseudoUnitary (P.conjugate σ.toRingEquiv).C)

/-- Equivariant classes above the tensor quotient split into the same set
of roots and the corresponding refined fiber above the Perron root. -/
def perronEquivOver {p : ℤ[X]} (mon : p.Monic) (irr : Irreducible p)
    (root : aeval (t.globalFPDim : ℂ) p = 0) :
    X ≃ {z : ℂ // aeval z p = 0} ×
      {x : X // classDimension (f x) = (t.globalFPDim : ℂ)} := by
  let g (x : X) := (perronEquiv mon irr root orbit (f x)).1
  have val (x : X) : (g x).val = classDimension (f x) := rfl
  refine (Equiv.sigmaFiberEquiv g).symm.trans (Equiv.sigmaEquivProdOfEquiv fun z => ?_)
  let c := complex_conjugate_of_irreducible mon irr z.property root
  let σ := c.choose
  have eq : σ.toRingEquiv z.val = (t.globalFPDim : ℂ) := c.choose_spec
  exact (move σ.toRingEquiv).subtypeEquiv fun x => by
    rw [Subtype.ext_iff,val,comm,classDimension_onTensor,← eq,σ.toRingEquiv.injective.eq_iff]

open scoped IntermediateField in
include move comm orbit in
theorem count_field_over (P : Realization ℂ h) :
    Nat.card X = Module.finrank ℚ ℚ⟮(t.globalFPDim : ℂ)⟯ *
      Nat.card {x : X // classDimension (f x) = (t.globalFPDim : ℂ)} := by
  have integral : IsIntegral ℤ (t.globalFPDim : ℂ) := by
    rw [← P.globalFPDim]
    exact (fusionGlobalFPDim_isIntegral (C := P.C) ℂ).map Complex.ofRealHom.toIntAlgHom
  rw [Nat.card_congr (perronEquivOver f move comm orbit (minpoly.monic integral)
    (minpoly.irreducible integral) (minpoly.aeval ℤ _)),Nat.card_prod,
    card_complex_roots_of_irreducible (minpoly.monic integral) (minpoly.irreducible integral),
    ← Codegree.degree_finrank integral]
  rfl

end Realization

namespace BraidedRealization

variable {k : Type w} [Field k] [IsAlgClosed k]

theorem conjugate_braided (P Q : BraidedRealization k h) (σ : k ≃+* k)
    (e : (braidedSetoid k h).r P Q) :
    (braidedSetoid k h).r (P.conjugate σ) (Q.conjugate σ) := by
  obtain ⟨E⟩ := e
  exact ⟨E.conjugateScalars σ⟩

theorem conjugate_marked (P Q : BraidedRealization k h) (σ : k ≃+* k)
    (e : (markedSetoid k h).r P Q) :
    (markedSetoid k h).r (P.conjugate σ) (Q.conjugate σ) := by
  obtain ⟨E,m⟩ := e
  exact ⟨E.conjugateScalars σ,m⟩

theorem conjugate_symm_marked (P : BraidedRealization k h) (σ : k ≃+* k) :
    (markedSetoid k h).r ((P.conjugate σ).conjugate σ.symm) P := by
  refine ⟨{ equiv := CategoryTheory.Equivalence.refl
            linear := ⟨?_⟩
            additive := inferInstanceAs (𝟭 P.C).Additive
            braided := inferInstanceAs (𝟭 P.C).Braided },fun _ => ⟨Iso.refl _⟩⟩
  intro X Y f b
  exact congrArg (fun c : k => c • ((𝟭 P.C).map f)) (σ.symm_apply_apply b)

theorem conjugate_symm_braided (P : BraidedRealization k h) (σ : k ≃+* k) :
    (braidedSetoid k h).r ((P.conjugate σ).conjugate σ.symm) P := by
  obtain ⟨E,_⟩ := P.conjugate_symm_marked σ
  exact ⟨E⟩

def onBraided (σ : k ≃+* k) : Equiv.Perm (Quotient (braidedSetoid.{u,v,w} k h)) :=
  conjugateClasses (braidedSetoid k h) conjugate conjugate_braided conjugate_symm_braided σ

/-- Scalar conjugation retains the numbering and commutes with relabeling. -/
def onMarkedBraided (σ : k ≃+* k) : Equiv.Perm (Quotient (markedSetoid.{u,v,w} k h)) :=
  conjugateClasses (markedSetoid k h) conjugate conjugate_marked conjugate_symm_marked σ

theorem onMarkedBraided_smul (σ : k ≃+* k) (g : t.automorphisms)
    (x : Quotient (markedSetoid k h)) :
    onMarkedBraided σ (g • x) = g • onMarkedBraided σ x := by
  obtain ⟨P⟩ := x
  rfl

theorem forgetMarking_onMarkedBraided (σ : k ≃+* k) (x : Quotient (markedSetoid k h)) :
    forgetMarking k h (onMarkedBraided σ x) = onBraided σ (forgetMarking k h x) := by
  obtain ⟨P⟩ := x
  rfl

theorem forgetBraiding_onBraided (σ : k ≃+* k) (x : Quotient (braidedSetoid k h)) :
    forgetBraiding k h (onBraided σ x) = Realization.onTensor σ (forgetBraiding k h x) := by
  obtain ⟨P⟩ := x
  rfl

theorem classDimension_onBraided (σ : k ≃+* k) (x : Quotient (braidedSetoid k h)) :
    classDimension (onBraided σ x) = σ (classDimension x) := by
  rw [classDimension, Function.comp_apply, forgetBraiding_onBraided,Realization.classDimension_onTensor]
  rfl

open scoped IntermediateField in
theorem braided_count_field (P : Realization ℂ h)
    (orbit : ∀ R : Realization.{u,v} ℂ h,
      ∃ σ : ℂ ≃ₐ[ℚ] ℂ, IsPseudoUnitary (R.conjugate σ.toRingEquiv).C) :
    Nat.card (Quotient (braidedSetoid.{u,v} ℂ h)) =
      Module.finrank ℚ ℚ⟮(t.globalFPDim : ℂ)⟯ *
        Nat.card (DimensionFiber.{u,v} h (t.globalFPDim : ℂ)) :=
  Realization.count_field_over (forgetBraiding ℂ h) onBraided forgetBraiding_onBraided orbit P

end BraidedRealization
end CatLib.FusionTable
