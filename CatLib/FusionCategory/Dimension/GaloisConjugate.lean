/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:18:21 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.PseudoUnitary
public import CatLib.TensorCategory.Semisimple.FusionConstructors
public import CatLib.TensorCategory.Pivotal.SimpleDimension

/-! # Galois conjugation of a fusion category

Changing scalars along the inverse field automorphism preserves the tensor
product and its multiplicities. Endomorphisms of the unit acquire conjugate
scalar coordinates.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k]

/-- A basis of the twisted space indexed by the original dimension. -/
def conjugateBasis {V : Type*} [AddCommGroup V] [m : Module k V] [FiniteDimensional k V]
    (σ : k ≃+* k) :
    let n := Module.finrank k V
    letI := Module.compHom V σ.symm.toRingHom
    Module.Basis (Fin n) k V := by
  exact @Module.Basis.mapCoeffs _ k V _ _ m (Module.finBasis k V) k _ (Module.compHom V σ.symm.toRingHom) σ
    (fun c x => by change (σ.symm (σ c)) • x = c • x; rw [σ.symm_apply_apply])

variable {C : Type*} [Category* C] [F : FusionCategory k C]

/-- The linear structure with scalar action `r • f = σ⁻¹(r) • f`. -/
@[instance_reducible] def conjugateLinear (σ : k ≃+* k) : Linear k C where
  homModule X Y := Module.compHom (X ⟶ Y) σ.symm.toRingHom
  smul_comp _ _ _ r f g := Linear.smul_comp _ _ _ (σ.symm r) f g
  comp_smul _ _ _ f r g := Linear.comp_smul _ _ _ f (σ.symm r) g

/-- Twist the scalar action of a fusion category, preserving its underlying
abelian and rigid monoidal categories. -/
@[instance_reducible] def FusionCategory.conjugate (σ : k ≃+* k) : FusionCategory k C := by
  let finite (X Y : C) := conjugateBasis (V:=X ⟶ Y) σ
  have length := LocallyFinite.finite_length (k:=k) (C:=C)
  have semi := IsMultifusionCategory.semisimple (k:=k) (C:=C)
  have units := IsTensorCategory.unit_scalars (k:=k) (C:=C)
  have wl := MonoidalLinear.whiskerLeft_smul (R:=k) (C:=C)
  have wr := MonoidalLinear.smul_whiskerRight (R:=k) (C:=C)
  letI : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k:=k)
  letI : Linear k C := conjugateLinear σ
  letI : IsMultitensorCategory k C := {
    hom_finite := fun X Y => Module.Finite.of_basis (finite X Y)
    finite_length := length
    whiskerLeft_smul := by intro X Y Z r f; exact wl X (σ.symm r) f
    smul_whiskerRight := by intro r Y Z f X; exact wr (σ.symm r) f X }
  letI := IsFusionCategory.ofSemisimple k C semi (units.comp σ.symm.bijective)
  exact FusionCategory.ofExisting k C

/-- A linear functor stays linear when both scalar actions are twisted by `σ`. -/
theorem conjugate_linear (σ : k ≃+* k) {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] (F : C ⥤ D) [F.Linear k] :
    letI := FusionCategory.conjugate (C := C) σ
    letI := FusionCategory.conjugate (C := D) σ
    F.Linear k := by
  exact @Functor.Linear.mk k _ C D _ _ _ _ (conjugateLinear σ) (conjugateLinear σ) F
    (fun f r => F.map_smul (σ.symm r) f)

/-- Both scalar structures give identical fusion coefficients, with the
identity identification on simple objects. -/
theorem conjugate_fusionMultiplicity (σ : k ≃+* k) (X Y Z : C) :
    let n := fusionMultiplicity k X Y Z
    letI := FusionCategory.conjugate (C:=C) σ
    fusionMultiplicity k X Y Z = n := by
  let b := conjugateBasis (V:=Z ⟶ X ⊗ Y) σ
  exact (@Module.finrank_eq_card_basis _ _ _ _ (Module.compHom _ σ.symm.toRingHom) _ _ _ b).trans (Fintype.card_fin _)

/-- Frobenius–Perron dimension is invariant under scalar conjugation. -/
theorem conjugate_globalFPDim (σ : k ≃+* k) :
    let D := fusionGlobalFPDim (C:=C) k
    letI := FusionCategory.conjugate (C:=C) σ
    fusionGlobalFPDim (C:=C) k = D := rfl

/-- A scalar extracted from an endomorphism of the tensor unit is conjugated
when the scalar action is twisted along the inverse automorphism. -/
theorem conjugate_unit_scalar (σ : k ≃+* k) (x : End (𝟙_ C)) :
    let a := (TensorCategory.unitEndEquiv (k:=k) (C:=C)).symm x
    letI := FusionCategory.conjugate (C:=C) σ
    (TensorCategory.unitEndEquiv (k:=k) (C:=C)).symm x = σ a := by
  let a := (TensorCategory.unitEndEquiv (k:=k) (C:=C)).symm x
  have h : (algebraMap k (End (𝟙_ C))) a = x :=
    (TensorCategory.unitEndEquiv (k:=k) (C:=C)).apply_symm_apply x
  let := FusionCategory.conjugate (C:=C) σ
  apply (TensorCategory.unitEndEquiv (k:=k) (C:=C)).injective
  rw [AlgEquiv.apply_symm_apply]
  change x = (algebraMap k (End (𝟙_ C))) (σ a)
  exact h.symm.trans (congrArg (fun r => _) (σ.symm_apply_apply a).symm)

/-- Twisting the scalar action conjugates each squared norm, including
the summands of pivotal Gauss sums. -/
theorem conjugate_squaredNormOfIso (σ : k ≃+* k) {X : C} (e : X ≅ (doubleDual C).obj X) :
    let a := squaredNormOfIso k e
    letI := FusionCategory.conjugate (C:=C) σ
    squaredNormOfIso k e = σ a := by
  have hf := squaredNormOfIso_eq k e
  let G := FusionCategory.conjugate (C:=C) σ
  have he := @squaredNormOfIso_eq C _ G.abelian G.monoidal k _ G.linear G.rigid
    G.monoidalPreadditive G.toIsFusionCategory X e
  dsimp only
  rw [he, hf, map_mul, conjugate_unit_scalar (F:=F), conjugate_unit_scalar (F:=F)]

/-- The categorical dimension of the conjugate is the conjugate of the
categorical dimension, with the same chosen double-dual identifications. -/
theorem conjugate_categoricalDim (σ : k ≃+* k) (e : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    let E := categoricalDimOfIso k e
    letI := FusionCategory.conjugate (C:=C) σ
    categoricalDimOfIso k e = σ E := by
  dsimp only [categoricalDimOfIso]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => conjugate_squaredNormOfIso σ (e i)

/-- Lemma 2.2 of Dong–Palcoux–Plessis. A Galois conjugate of the global
dimension attaining the Perron dimension gives a pseudo-unitary fusion
category by twisting the scalar action. -/
theorem pseudoUnitary_conjugate_of_dimension {D : Type*} [Category* D] [FusionCategory ℂ D]
    (σ : ℂ ≃ₐ[ℚ] ℂ) (e : ∀ i : SimpleClass D, i.rep ≅ (doubleDual D).obj i.rep)
    (attains : σ (categoricalDimOfIso ℂ e) = (fusionGlobalFPDim (C:=D) ℂ : ℂ)) :
    letI := FusionCategory.conjugate (C:=D) σ.toRingEquiv
    IsPseudoUnitary D := by
  exact ⟨e,(conjugate_categoricalDim σ.toRingEquiv e).trans (attains.trans
    (congrArg ((↑) : ℝ → ℂ) (conjugate_globalFPDim (C:=D) σ.toRingEquiv)).symm)⟩

/-- For a fixed field automorphism, pseudo-unitarity of the conjugate is
equivalent to its sending the intrinsic dimension to the Perron dimension. -/
theorem pseudoUnitary_conjugate_iff_dimension {D : Type*} [Category* D] [FusionCategory ℂ D]
    (σ : ℂ ≃ₐ[ℚ] ℂ) (e : ∀ i : SimpleClass D, i.rep ≅ (doubleDual D).obj i.rep) :
    (letI := FusionCategory.conjugate (C := D) σ.toRingEquiv
     IsPseudoUnitary D) ↔ σ (categoricalDimOfIso ℂ e) = (fusionGlobalFPDim (C:=D) ℂ : ℂ) := by
  refine ⟨?_, pseudoUnitary_conjugate_of_dimension σ e⟩
  have dim := conjugate_categoricalDim σ.toRingEquiv e
  have fp := conjugate_globalFPDim (C:=D) σ.toRingEquiv
  let := FusionCategory.conjugate (C:=D) σ.toRingEquiv
  rintro ⟨e',h⟩
  exact dim.symm.trans ((FusionCenter.categoricalDimOfIso_independent ℂ e e').trans
    (h.trans (congrArg ((↑) : ℝ → ℂ) fp)))

end CatLib
