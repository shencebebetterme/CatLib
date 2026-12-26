/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The Drinfeld centre of a split semisimple category is a fusion category.
-/
public import CatLib.TensorCategory.Center.Averaging.Averaging
public import CatLib.TensorCategory.Center.Averaging.Biproduct
public import CatLib.TensorCategory.Center.Averaging.InductionDimension
public import CatLib.CategoryTheory.Semisimple.Abelian.Indecomposable
public import CatLib.TensorCategory.Center.Fusion.Rigid

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-! # The Drinfeld centre of a split semisimple category is a fusion category -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace CatLib.TensorCategory

namespace Center
open CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]
variable {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]

/-- The morphism spaces of the Drinfeld centre are finite dimensional when those of `C` are:
they are subspaces. -/
theorem finite_hom (hfin : ∀ A B : C, Module.Finite k (A ⟶ B)) (S T : Center C) :
    Module.Finite k (S ⟶ T) := by
  have := hfin ((Center.forget C).obj S) ((Center.forget C).obj T)
  exact FiniteDimensional.of_injective ((Center.forget C).mapLinearMap k) (Center.forget C).map_injective

/-- The endomorphisms of the unit object of the Drinfeld centre are the scalars when those of
the unit object of `C` are. -/
theorem algebraMap_end_unit_bijective
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    Function.Bijective (algebraMap k (End (𝟙_ (Center C)))) := by
  constructor
  · intro c c' h
    apply hunit.1
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h ⊢
    apply End.ext
    exact (forget_map_smul k c (𝟙 (𝟙_ (Center C)))).symm.trans
      ((congrArg (fun f : End (𝟙_ (Center C)) => (Center.forget C).map f.asHom) h).trans
        (forget_map_smul k c' (𝟙 (𝟙_ (Center C)))))
  · intro f
    obtain ⟨c, hc⟩ := hunit.2 (End.of ((Center.forget C).map f.asHom))
    refine ⟨c, End.ext ((Center.forget _).map_injective ?_)⟩
    rw [Algebra.algebraMap_eq_smul_one] at hc ⊢
    exact (forget_map_smul k c (𝟙 (𝟙_ (Center C)))).trans (congrArg End.asHom hc)

variable [RigidCategory C] [HasFiniteBiproducts C] [IsIdempotentComplete C]
variable {ι : Type*} [Fintype ι] {X : ι → C}

/-- **The Drinfeld centre is a fusion category.** Let `C` be a rigid monoidal linear category
with finite direct sums, split idempotents, finite-dimensional morphism spaces, a finite split
semisimple family and scalar endomorphisms of the unit object. If every morphism of the Drinfeld
centre is von Neumann regular in the centre, then the Drinfeld centre is a fusion category. -/
theorem isFusion_of_regular (h : CenterInduction.IsSplitSemisimple k X)
    (hfin : ∀ A B : C, Module.Finite k (A ⟶ B))
    (hreg : ∀ {A B : Center C} (φ : A ⟶ B), ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ)
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    AdmitsFusion k (Center C) := by
  have : IsIdempotentComplete (Center C) := CenterRetract.isIdempotentComplete
  have : HasFiniteBiproducts (Center C) := CenterBiproduct.hasFiniteBiproducts
  have hG : ∀ A : Center C, 𝟙 A ≠ 0 → ∃ (i : ι)
      (f : (show Center C from CenterInduction.induction (fun i => (X i)ᘁ) (X i) h) ⟶ A),
      f ≠ 0 :=
    fun A hA => CenterInduction.exists_induction_hom_ne_zero' (fun i => (X i)ᘁ) h A hA
  exact SemisimpleAbelian.isFusion_of_regular k hreg (finite_hom hfin) _ hG
    ⟨inferInstance⟩ inferInstance inferInstance (algebraMap_end_unit_bijective hunit)

section Dimension

variable (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)] [∀ i, ExactPairing (X' i) (X i)]

omit [RigidCategory C] [HasFiniteBiproducts C] [IsIdempotentComplete C] in
include X' in
/-- **Regularity of the Drinfeld centre.** Let `X` be a finite split semisimple family of
nonzero objects with two-sided duals `X' i`, containing the unit object up to isomorphism, and
let `d i`, `d' i` be the left and right dimensions of `X i`. If `∑ i, d i * d' i ≠ 0`, every
morphism of the Drinfeld centre is von Neumann regular in the centre. -/
theorem exists_comp_comp_eq_of_dim_ne_zero (h : CenterInduction.IsSplitSemisimple k X)
    (h0 : ∀ i, 𝟙 (X i) ≠ 0) (hu : ∃ u, Nonempty (X u ≅ 𝟙_ C)) (d d' : ι → k)
    (hd : ∀ i, Pivotal.leftTrace (X i) (X' i) (𝟙 _) = d i • 𝟙 _)
    (hd' : ∀ i, Pivotal.rightTrace (X i) (X' i) (𝟙 _) = d' i • 𝟙 _)
    (hdim : ∑ i, d i * d' i ≠ 0) {A B : Center C} (φ : A ⟶ B) :
    ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ := by
  refine CenterAveraging.exists_comp_comp_eq X X' d hd h.orth h.scalar h0 hu h.decomp d' hd' hdim
    (fun {A B} f => ?_) φ
  obtain ⟨D⟩ := h.decomp A
  obtain ⟨E⟩ := h.decomp B
  exact SemisimpleAbelian.exists_regular_of_cover D.ι D.π D.total E.ι E.π E.total
    (fun a b t ht => (SemisimpleAbelian.eq_zero_or_isIso_of_split k X h.scalar
      (fun i j hij f => h.orth.eq_zero hij f) _ _ t).resolve_left ht) f

include X' in
/-- **The Drinfeld centre of a split semisimple category of nonzero dimension is a fusion
category.** Let `C` be a rigid monoidal linear category with finite direct sums, split
idempotents, finite-dimensional morphism spaces and scalar endomorphisms of the unit object,
and `X` a finite split semisimple family of nonzero objects with two-sided duals, containing
the unit object up to isomorphism. If the sum of the products of the left and right dimensions
of the `X i` is not zero, the Drinfeld centre of `C` is a fusion category. -/
theorem isFusion_of_dim_ne_zero (h : CenterInduction.IsSplitSemisimple k X)
    (h0 : ∀ i, 𝟙 (X i) ≠ 0) (hu : ∃ u, Nonempty (X u ≅ 𝟙_ C)) (d d' : ι → k)
    (hd : ∀ i, Pivotal.leftTrace (X i) (X' i) (𝟙 _) = d i • 𝟙 _)
    (hd' : ∀ i, Pivotal.rightTrace (X i) (X' i) (𝟙 _) = d' i • 𝟙 _)
    (hdim : ∑ i, d i * d' i ≠ 0) (hfin : ∀ A B : C, Module.Finite k (A ⟶ B))
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    AdmitsFusion k (Center C) :=
  isFusion_of_regular h hfin
    (fun φ => exists_comp_comp_eq_of_dim_ne_zero X' h h0 hu d d' hd hd' hdim φ) hunit

end Dimension

end Center

end CatLib.TensorCategory
