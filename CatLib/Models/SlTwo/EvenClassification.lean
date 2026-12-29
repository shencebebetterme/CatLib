/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:49:18 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenComparison
public import CatLib.Models.SlTwo.Prime
public import CatLib.FusionCategory.Grothendieck.ConjugateRealization
public import CatLib.FusionCategory.BraidedResize
public import CatLib.TensorCategory.Functor.Equivalence.Properties
public import CatLib.NumberTheory.PrimitiveAutomorphism
public import CatLib.Modular.TwistTransport
import CatLib.FusionCategory.Frobenius.ModularPullback

/-! # All forms of the odd-level adjoint SU(2) categories

Every allowed root of unity occurs by conjugating the scalar action on
the actual even part of SU(2). Tensor and braided realizations of the
fusion rule in arbitrary universes are compared with these models by
linear equivalences. For ribbon realizations the comparison carries the
twists as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory MonoidalCategory Tadpole FusionCenter Transitive SU2
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- A twist-preserving linear tensor equivalence identifies all simple
twist scalars in the intrinsic numbering. -/
theorem even_label_twist {ℓ : ℕ} {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [BraidedCategory C] [BraidedCategory D]
    (odd : ℓ % 2 = 1) (e : Fin (ℓ/2+1) ≃ SimpleClass C) (f : Fin (ℓ/2+1) ≃ SimpleClass D)
    (h : categoryTable ℂ e = evenTable ℓ) (g : categoryTable ℂ f = evenTable ℓ)
    (E : C ≌ D) [E.functor.Monoidal] [E.functor.Additive] [E.functor.Linear ℂ]
    (r : RibbonStructure C) (s : RibbonStructure D)
    (w : TensorCategory.PreservesTwist E.functor r.θ s.θ) (i : Fin (ℓ/2+1)) :
    twistScalar ℂ r (e i) = twistScalar ℂ s (f i) := by
  rw [← even_label_map odd e f h g E i]
  exact (twistScalar_map_equivalence r s E w (e i)).symm

abbrev evenBraidParameter {ℓ : ℕ} (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ)
    (P : FusionTable.BraidedRealization.{1,0,0} ℂ (evenTable_laws ℓ)) : ℂ :=
  (Alcove.ofTable odd P.labels P.table_eq).braidParameter (by omega)

theorem evenBraidParameter_conjugate {ℓ : ℕ} (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ)
    (P : FusionTable.BraidedRealization.{1,0,0} ℂ (evenTable_laws ℓ)) (σ : ℂ ≃+* ℂ) :
    evenBraidParameter odd pos (P.conjugate σ) = σ (evenBraidParameter odd pos P) :=
  (Alcove.ofTable odd P.labels P.table_eq).conjugate_parameter (by omega) σ

theorem evenBraidParameter_primitive {ℓ : ℕ} (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ)
    (P : FusionTable.BraidedRealization.{1,0,0} ℂ (evenTable_laws ℓ)) :
    IsPrimitiveRoot (evenBraidParameter odd pos P) (ℓ+2) :=
  even_parameter_primitive odd pos P.labels P.table_eq

namespace SU2

/-- The standard realization by the actual full subcategory. -/
def evenStandard (ℓ : ℕ) : FusionTable.RibbonRealization.{1,0,0} ℂ (evenTable_laws ℓ) :=
  .ofTable ℂ _ (EvenPart ℓ) (evenLabels ℓ) (even_categoryTable ℓ) (evenRibbon ℓ)

/-- The odd-level even model with its scalars conjugated by `σ`. -/
def evenModel (ℓ : ℕ) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    FusionTable.RibbonRealization.{1,0,0} ℂ (evenTable_laws ℓ) :=
  (evenStandard ℓ).conjugate σ.toRingEquiv

variable {ℓ : ℕ} (σ : ℂ ≃ₐ[ℚ] ℂ) (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ)

private theorem model_twist (Q : FusionTable.RibbonRealization.{1,0,0} ℂ (evenTable_laws ℓ))
    (i : Fin (ℓ/2+1)) :
    twistScalar ℂ (Q.conjugate σ.toRingEquiv).ribbon ((Q.conjugate σ.toRingEquiv).labels i) =
      σ (twistScalar ℂ Q.ribbon (Q.labels i)) :=
  conjugate_twistScalar Q.ribbon σ.toRingEquiv _

private theorem standard_twist (i : Fin (ℓ/2+1)) :
    twistScalar ℂ (evenStandard ℓ).ribbon ((evenStandard ℓ).labels i) =
      twist ℓ (evenWeight ℓ i) :=
  even_twist ℓ i

theorem evenModel_twist (i : Fin (ℓ/2+1)) :
    twistScalar ℂ (evenModel ℓ σ).ribbon ((evenModel ℓ σ).labels i) =
      σ (twist ℓ (evenWeight ℓ i)) :=
  (model_twist σ (evenStandard ℓ) i).trans (congrArg σ (standard_twist i))

private theorem model_dim (Q : FusionTable.RibbonRealization.{1,0,0} ℂ (evenTable_laws ℓ))
    (i : Fin (ℓ/2+1)) :
    ribbonSimpleDimension (Q.conjugate σ.toRingEquiv).ribbon ((Q.conjugate σ.toRingEquiv).labels i) =
      σ (ribbonSimpleDimension Q.ribbon (Q.labels i)) :=
  conjugate_ribbonSimpleDimension Q.ribbon σ.toRingEquiv _

private theorem standard_dim (i : Fin (ℓ/2+1)) :
    ribbonSimpleDimension (evenStandard ℓ).ribbon ((evenStandard ℓ).labels i) =
      (qdim ℓ (evenWeight ℓ i) : ℂ) :=
  even_dim ℓ i

theorem evenModel_dim (i : Fin (ℓ/2+1)) :
    ribbonSimpleDimension (evenModel ℓ σ).ribbon ((evenModel ℓ σ).labels i) =
      σ (qdim ℓ (evenWeight ℓ i) : ℂ) :=
  (model_dim σ (evenStandard ℓ) i).trans (congrArg σ (standard_dim i))

theorem evenModel_parameter :
    evenBraidParameter odd pos (evenModel ℓ σ).toBraidedRealization =
      σ (evenBraidParameter odd pos (evenStandard ℓ).toBraidedRealization) :=
  evenBraidParameter_conjugate odd pos (evenStandard ℓ).toBraidedRealization σ.toRingEquiv

/-- Every primitive root occurs on an actual prime modular model. -/
theorem evenModel_realizes {z : ℂ} (hz : IsPrimitiveRoot z (ℓ+2)) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, evenBraidParameter odd pos (evenModel ℓ σ).toBraidedRealization = z := by
  have hp := evenBraidParameter_primitive odd pos (evenStandard ℓ).toBraidedRealization
  obtain ⟨σ,hσ⟩ := hp.exists_aut hz
  exact ⟨σ,(evenModel_parameter σ odd pos).trans hσ⟩

end SU2

variable {ℓ : ℕ} {C : Type*} [Category* C] [FusionCategory ℂ C]
    (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ) (e : Fin (ℓ/2+1) ≃ SimpleClass C)
    (h : categoryTable ℂ e = evenTable ℓ)
include odd pos h

/-- Every fusion realization is linearly tensor equivalent to a conjugate
of the actual adjoint SU(2) category. No braiding or pivot is assumed. -/
theorem even_tensor_model :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, TensorCategory.IsTensorEquivalent ℂ C (evenModel ℓ σ).C := by
  obtain ⟨B,c,f,E,l,⟨m⟩⟩ := FusionCategory.exists_standard_model ℂ C
  let a : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  have g := (categoryTable_of_equivalence E e).trans h
  let A := Alcove.ofTable odd _ g
  obtain ⟨z,hz,t⟩ := A.parameter
  rw [show 2*(ℓ/2)+3 = ℓ+2 by omega] at hz
  obtain ⟨σ,hσ⟩ := evenModel_realizes odd pos hz
  refine ⟨σ,((TensorCategory.isTensorEquivalent_iff ℂ C B).mpr ⟨E,m,a,l⟩).trans ?_⟩
  apply (even_tensor_iff odd _ (evenModel ℓ σ).labels g (evenModel ℓ σ).table_eq).mpr
  let P := Alcove.ofTable odd (evenModel ℓ σ).labels (evenModel ℓ σ).table_eq
  have ep : P.braidParameter (by omega) = z := hσ
  exact t.trans (by rw [P.loop_parameter (by omega),ep])

variable [BraidedCategory C]

/-- The same comparison can be made braided, with no ribbon hypothesis. -/
theorem even_braided_model :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, TensorCategory.IsBraidedEquivalent ℂ C (evenModel ℓ σ).C := by
  obtain ⟨B,c,f,⟨E⟩⟩ := BraidedFusionCategory.exists_standard_model ℂ C
  have g := (categoryTable_of_equivalence E.symm.equiv e).trans h
  obtain ⟨σ,hσ⟩ := evenModel_realizes odd pos (even_parameter_primitive odd pos _ g)
  exact ⟨σ,((TensorCategory.isBraidedEquivalent_iff_nonempty ℂ C B).mpr ⟨E.symm⟩).trans
    ((even_braided_iff odd pos _ (evenModel ℓ σ).labels g (evenModel ℓ σ).table_eq).mpr hσ.symm)⟩

theorem even_ribbon_model (r : RibbonStructure C) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, TensorCategory.IsRibbonEquivalent ℂ r.θ (evenModel ℓ σ).ribbon.θ := by
  let := even_unique_pivot odd e h
  obtain ⟨σ,q⟩ := even_braided_model odd pos e h
  exact ⟨σ,(r.ribbon_iff_braided_of_unique_pivot ℂ _).mpr q⟩

/-- Dimensions and twists use the same Galois automorphism and numbering. -/
theorem even_scalar_data (r : RibbonStructure C) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
      (∀ i, ribbonSimpleDimension r (e i) = σ (qdim ℓ (evenWeight ℓ i) : ℂ)) ∧
      ∀ i, twistScalar ℂ r (e i) = σ (twist ℓ (evenWeight ℓ i)) := by
  obtain ⟨σ,q⟩ := even_braided_model odd pos e h
  obtain ⟨E,b,a,l⟩ := (TensorCategory.isBraidedEquivalent_iff ℂ C _).mp q
  let := even_unique_pivot odd e h
  let P := evenModel ℓ σ
  let := BraidedFusionCategory.ofExisting ℂ P.C
  refine ⟨σ,fun i => ?_,fun i => ?_⟩
  · rw [← evenModel_dim σ i,
      (RibbonStructure.subsingleton_of_unique_pivot C).elim r (P.ribbon.pullback E.functor)]
    exact Frobenius.dimension_pullback_of_iso ℂ E P.ribbon
      (even_label_iso odd e P.labels h P.table_eq E i).some
  rw [← evenModel_twist σ i]
  exact even_label_twist odd e P.labels h P.table_eq E r P.ribbon
    (r.map_of_unique_pivot P.ribbon E.functor) i

/-- A single Galois automorphism gives every twist, in integral-spin order. -/
theorem even_twists (r : RibbonStructure C) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ i, twistScalar ℂ r (e i) = σ (twist ℓ (evenWeight ℓ i)) := by
  obtain ⟨σ,_,t⟩ := even_scalar_data odd pos e h r
  exact ⟨σ,t⟩

end CatLib.SlTwo
