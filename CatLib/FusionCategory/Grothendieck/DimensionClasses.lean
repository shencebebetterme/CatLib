/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:26:22 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.ConjugateRealization
public import CatLib.TensorCategory.Equivalence.GlobalDimension

/-! # Global dimension on tensor equivalence classes of a based ring

Conjugating the scalar action on a realization moves its global dimension
by the given automorphism. This operation on tensor classes is invertible,
so dimensions belonging to the same orbit have equinumerous fibers.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable.Realization
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {k : Type w} [Field k] [IsAlgClosed k] {n : ℕ} {t : FusionTable n}
    {unit dual} {h : t.Laws unit dual}

theorem conjugate_tensor (P Q : Realization k h) (σ : k ≃+* k)
    (e : (tensorSetoid k h).r P Q) :
    (tensorSetoid k h).r (P.conjugate σ) (Q.conjugate σ) := by
  obtain ⟨E,l,m⟩ := e
  exact ⟨E,conjugate_linear σ E.functor,m⟩

theorem conjugate_symm_tensor (P : Realization k h) (σ : k ≃+* k) :
    (tensorSetoid k h).r ((P.conjugate σ).conjugate σ.symm) P := by
  refine ⟨CategoryTheory.Equivalence.refl,⟨?_⟩,⟨inferInstance⟩⟩
  intro X Y f a
  exact congrArg (fun b : k => b • ((𝟭 P.C).map f)) (σ.symm_apply_apply a)

/-- Simultaneous change of scalars gives a permutation of unmarked tensor classes. -/
def onTensor (σ : k ≃+* k) : Equiv.Perm (Quotient (tensorSetoid.{u,v,w} k h)) where
  toFun := Quotient.map (fun P => P.conjugate σ) (fun P Q => conjugate_tensor P Q σ)
  invFun := Quotient.map (fun P => P.conjugate σ.symm) (fun P Q => conjugate_tensor P Q σ.symm)
  left_inv := by
    rintro ⟨P⟩
    exact Quotient.sound (conjugate_symm_tensor P σ)
  right_inv := by
    rintro ⟨P⟩
    exact Quotient.sound (conjugate_symm_tensor P σ.symm)

/-- The intrinsic dimension is independent of markings and pivotality. -/
def classDimension : Quotient (tensorSetoid.{u,v,w} k h) → k :=
  Quotient.lift (fun P => TensorCategory.globalDim k P.C)
    (fun P Q a => ((tensorSetoid_iff P Q).mp a).globalDim_eq)

@[simp] theorem classDimension_mk (P : Realization k h) :
    classDimension (Quotient.mk (tensorSetoid k h) P) = TensorCategory.globalDim k P.C := rfl

theorem classDimension_onTensor (σ : k ≃+* k) (x : Quotient (tensorSetoid k h)) :
    classDimension (onTensor σ x) = σ (classDimension x) := by
  obtain ⟨P⟩ := x
  exact conjugate_globalDim (C := P.C) σ

-- Realizations keep independent object and Hom universes.
set_option linter.checkUnivs false in
variable (h) in
/-- The unmarked tensor classes of a prescribed global dimension. -/
abbrev DimensionFiber (z : k) :=
  {x : Quotient (tensorSetoid.{u,v,w} k h) // classDimension x = z}

/-- Any automorphism sending one dimension to another gives an equivalence
between the corresponding fibers. -/
def dimensionFiberEquiv {z w : k} (σ : k ≃+* k) (eq : σ z = w) :
    DimensionFiber.{u,v} h z ≃ DimensionFiber h w :=
  Equiv.subtypeEquiv (onTensor σ) fun x => by
    rw [classDimension_onTensor,← eq,σ.injective.eq_iff]

/-- Suppose all possible dimensions lie in one orbit. The remaining
classification problem is then exactly the fiber at a single dimension. -/
def classesEquivFiber {S : k → Prop}
    (roots : ∀ P : Realization.{u,v} k h, S (TensorCategory.globalDim k P.C))
    (z : k) (orbit : ∀ x, S x → ∃ σ : k ≃+* k, σ x = z) :
    Quotient (tensorSetoid.{u,v} k h) ≃ {x // S x} × DimensionFiber h z := by
  let d (x : Quotient (tensorSetoid.{u,v} k h)) : {x // S x} :=
    ⟨classDimension x, Quotient.inductionOn x roots⟩
  refine (Equiv.sigmaFiberEquiv d).symm.trans (Equiv.sigmaEquivProdOfEquiv fun x => ?_)
  let a : {y // d y = x} ≃ DimensionFiber.{u,v} h x.val :=
    Equiv.subtypeEquivRight fun _ => Subtype.ext_iff
  exact a.trans (dimensionFiberEquiv (orbit _ x.property).choose (orbit _ x.property).choose_spec)

end CatLib.FusionTable.Realization
