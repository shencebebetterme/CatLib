/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:26:22 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.ConjugateRealization
public import CatLib.TensorCategory.Equivalence.GlobalDimension
public import CatLib.FusionCategory.Grothendieck.ModelScalarAction

/-! # Global dimension on tensor equivalence classes of a based ring

Conjugating the scalar action on a realization moves its global dimension
by the given automorphism. This operation on tensor classes is invertible,
so dimensions belonging to the same orbit have equinumerous fibers.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionModel
universe u v w
variable {k : Type w} [Field k] [IsAlgClosed k]

/-- Intrinsic dimension on the unmarked tensor classes over an algebraically
closed field. No pivotal structure is part of a class. -/
def classDimension : Quotient (tensorSetoid.{u,v,w} k) → k :=
  Quotient.lift (fun P => TensorCategory.globalDim k P.carrier)
    (fun P Q a => ((tensorSetoid_iff P Q).mp a).globalDim_eq)

@[simp] theorem classDimension_mk (P : FusionModel k) :
    classDimension (Quotient.mk (tensorSetoid k) P) = TensorCategory.globalDim k P.carrier := rfl

/-- The intrinsic dimension intertwines the scalar action on tensor classes
with the action on the ground field. -/
theorem classDimension_scalarAction (σ : RingAut k) (x : Quotient (tensorSetoid k)) :
    classDimension (scalarAction k σ x) = σ (classDimension x) := by
  obtain ⟨P⟩ := x
  exact conjugate_globalDim (C := P.carrier) σ

end CatLib.FusionModel

namespace CatLib.FusionTable

/-- Pass a scalar change and its inverse to the quotient. Each need only be
an inverse up to the supplied equivalence relation. -/
def conjugateClasses {k X : Type*} [Field k] (s : Setoid X)
    (act : X → (k ≃+* k) → X)
    (map : ∀ x y σ, s.r x y → s.r (act x σ) (act y σ))
    (cancel : ∀ x σ, s.r (act (act x σ) σ.symm) x)
    (σ : k ≃+* k) : Equiv.Perm (Quotient s) where
  toFun := Quotient.map (fun x => act x σ) (fun x y => map x y σ)
  invFun := Quotient.map (fun x => act x σ.symm) (fun x y => map x y σ.symm)
  left_inv x := Quotient.inductionOn x fun a => Quotient.sound (cancel a σ)
  right_inv x := Quotient.inductionOn x fun a => Quotient.sound (cancel a σ.symm)

end CatLib.FusionTable

namespace CatLib.FusionTable.Realization
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {k : Type w} [Field k] [IsAlgClosed k] {n : ℕ} {t : FusionTable n}
    {unit dual} {h : t.Laws unit dual}

/-- The classes of realizations embed into the classes of all fusion categories.
The table is unmarked on both sides. -/
def forgetTable (k : Type w) [Field k] (h : t.Laws unit dual) :
    Quotient (tensorSetoid.{u,v,w} k h) ↪ Quotient (FusionModel.tensorSetoid.{u,v,w} k) where
  toFun := Quotient.map (fun P => (⟨P.C⟩ : FusionModel k)) (fun _ _ e => e)
  inj' := by
    rintro ⟨P⟩ ⟨Q⟩ e
    exact Quotient.sound (Quotient.exact (a := (⟨P.C⟩ : FusionModel k))
      (b := (⟨Q.C⟩ : FusionModel k)) e)

theorem conjugate_tensor (P Q : Realization k h) (σ : k ≃+* k)
    (e : (tensorSetoid k h).r P Q) :
    (tensorSetoid k h).r (P.conjugate σ) (Q.conjugate σ) :=
  (tensorSetoid_iff _ _).mpr (((tensorSetoid_iff P Q).mp e).conjugateScalars σ)

theorem conjugate_symm_tensor (P : Realization k h) (σ : k ≃+* k) :
    (tensorSetoid k h).r ((P.conjugate σ).conjugate σ.symm) P :=
  (tensorSetoid_iff _ _).mpr ((⟨P.C⟩ : FusionModel k).conjugate_symm σ)

/-- Simultaneous change of scalars gives a permutation of unmarked tensor classes. -/
def onTensor (σ : k ≃+* k) : Equiv.Perm (Quotient (tensorSetoid.{u,v,w} k h)) :=
  conjugateClasses (tensorSetoid k h) conjugate conjugate_tensor conjugate_symm_tensor σ

/-- The action on a fixed fusion table is the restriction of scalar
conjugation on the unmarked tensor classes. -/
theorem forgetTable_onTensor (σ : RingAut k) (x : Quotient (tensorSetoid k h)) :
    forgetTable k h (onTensor σ x) =
      FusionModel.scalarAction k σ (forgetTable k h x) := by
  obtain ⟨P⟩ := x
  rfl

/-- Intrinsic dimension on the classes over a fixed fusion table. -/
def classDimension : Quotient (tensorSetoid.{u,v,w} k h) → k :=
  FusionModel.classDimension ∘ forgetTable k h

@[simp] theorem classDimension_mk (P : Realization k h) :
    classDimension (Quotient.mk (tensorSetoid k h) P) = TensorCategory.globalDim k P.C := rfl

theorem classDimension_onTensor (σ : k ≃+* k) (x : Quotient (tensorSetoid k h)) :
    classDimension (onTensor σ x) = σ (classDimension x) := by
  change FusionModel.classDimension (forgetTable k h (onTensor σ x)) = σ _
  rw [forgetTable_onTensor, FusionModel.classDimension_scalarAction]
  rfl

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
