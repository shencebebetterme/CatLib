/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
/-
The embedding of super vector spaces given by a fermion.
-/
public import CatLib.FusionCategory.FSymbol.GrothendieckRing
public import CatLib.CategoryTheory.Semisimple.Abelian.FullSubcategory
public import CatLib.TensorCategory.CentralizerFunctor
public import CatLib.TensorCategory.Equivalence.Simples
public import CatLib.TensorCategory.FPdimValues
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
public import CatLib.TensorCategory.NilpotentSubcategory
public import CatLib.FusionCategory.Pointed.Braided.Classification.Laws
public import CatLib.FusionCategory.Pointed.Braided.Realisation
public import CatLib.TensorCategory.ProdBraided.Laws
public import CatLib.TensorCategory.SignTwist
public import CatLib.TensorCategory.SubcategoryCentralizer
public import CatLib.Models.GradedVec.Scalar.SuperLine
public import CatLib.TensorCategory.SuperVec
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Ring.Units
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Tactic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
open CatLib
/-! # Fermions and embeddings of super vector spaces -/

universe v u

open CategoryTheory MonoidalCategory groupCohomology
open Multiplicative (ofAdd)

namespace CatLib.TensorCategory

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [Category.{v} M]
  [Preadditive M] [Linear k M] [MonoidalCategory M] [BraidedCategory M] [AdmitsFusion k M]

omit [CharZero k] in
/-- A fermion that no other non-trivial simple object centralizes gives an embedding of super
vector spaces whose image contains its centralizer. -/
theorem exists_superVec_embedding {ψ : M} (hψ : Simple ψ) (hψ1 : IsEmpty (ψ ≅ 𝟙_ M))
    (hψψ : Nonempty (ψ ⊗ ψ ≅ 𝟙_ M)) (hβ : (β_ ψ ψ).hom = (-1 : k) • 𝟙 (ψ ⊗ ψ))
    (hc : ∀ Y : M, Simple Y → Centralizes Y ψ → Nonempty (Y ≅ 𝟙_ M) ∨ Nonempty (Y ≅ ψ)) :
    ∃ (s : (SuperVec k).1 ⥤ M) (_ : s.Braided), s.Additive ∧ s.Linear k ∧ s.Full ∧ s.Faithful ∧
      braidedCentralizer s.essImage ≤ s.essImage := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := M)
  classical
  let _ : RigidCategory M := AdmitsMultitensor.rigidCategory k M
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := M)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := M)
  let P : ObjectProperty M := fun X => Nonempty (X ≅ ψ)
  let K : ObjectProperty M := braidedCentralizer P
  have hK : AdmitsFusion k K.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k K
  have hψK : K ψ := fun Y ⟨e⟩ => by
    refine Centralizes.of_iso_right e.symm ?_
    rw [centralize_iff, hβ, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]
    simp
  let ψK : K.FullSubcategory := ⟨ψ, hψK⟩
  have hψKs : Simple ψK := (SemisimpleAbelian.simple_fullSubcategory_iff (k := k) K ψK).2 hψ
  have h1K : Simple (𝟙_ K.FullSubcategory) := AdmitsTensor.simple_unit k _
  have hne : IsEmpty (ψK ≅ 𝟙_ K.FullSubcategory) := ⟨fun e => hψ1.false (K.ι.mapIso e)⟩
  obtain ⟨d⟩ := hψψ
  let x : Multiplicative (ZMod 2) → K.FullSubcategory := fun g =>
    if g = 1 then 𝟙_ K.FullSubcategory else ψK
  have hcases : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = ofAdd 1 := by decide
  have h01 : (ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
  have hx1 : x 1 = 𝟙_ K.FullSubcategory := if_pos rfl
  have hxa : x (ofAdd 1) = ψK := if_neg h01
  have hxs : ∀ g, Simple (x g) := fun g => by
    rcases hcases g with rfl | rfl
    · rw [hx1]; exact h1K
    · rw [hxa]; exact hψKs
  have hx : IsGroupOfSimples x := by
    refine IsGroupOfSimples.of_simple_unit h1K hxs (fun X hX => ?_) fun g h => ?_
    · have hXs : Simple X.obj := (SemisimpleAbelian.simple_fullSubcategory_iff (k := k) K X).1 hX
      rcases hc X.obj hXs (X.property ψ ⟨Iso.refl ψ⟩) with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
      · refine ⟨1, ⟨K.isoMk e ≪≫ eqToIso hx1.symm⟩, fun g ⟨e'⟩ => ?_⟩
        rcases hcases g with rfl | rfl
        · rfl
        · exact (hne.false ((e' ≪≫ eqToIso hxa).symm ≪≫ K.isoMk e)).elim
      · refine ⟨ofAdd 1, ⟨(K.isoMk e : X ≅ ψK) ≪≫ eqToIso hxa.symm⟩, fun g ⟨e'⟩ => ?_⟩
        rcases hcases g with rfl | rfl
        · exact (hne.false ((K.isoMk e : X ≅ ψK).symm ≪≫ e' ≪≫ eqToIso hx1)).elim
        · rfl
    · rcases hcases g with rfl | rfl <;> rcases hcases h with rfl | rfl
      · rw [one_mul, hx1]; exact ⟨λ_ _⟩
      · rw [one_mul, hx1]; exact ⟨λ_ _⟩
      · rw [mul_one, hx1]; exact ⟨ρ_ _⟩
      · rw [show (ofAdd 1 * ofAdd 1 : Multiplicative (ZMod 2)) = 1 by decide, hx1, hxa]
        exact ⟨K.isoMk d⟩
  obtain ⟨ζ, F, hFb, hFe, hFx⟩ := hx.exists_isBraidedEquivalence_vecG (k := k)
  have := hFe.1.additive
  have := hFe.1.linear
  have := hFe.2
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := K.FullSubcategory)
  have hdiag : ∀ g, (ζ.1.2 g g : k) = ((VecG.sVecCocycle k).1.2 g g : k) := by
    have key : ∀ g (s : k), (β_ (x g) (x g)).hom = s • 𝟙 (x g ⊗ x g) →
        (ζ.1.2 g g : k) = s := by
      intro g s hs
      obtain ⟨e⟩ := hFx g
      have h := map_braiding_self_eq_smul F
        (VecG.braiding_self_of_iso_single (ζ := ζ) (Iso.refl (VecG.single k _ g)))
      have h' := braiding_self_eq_smul_of_iso e h
      obtain ⟨t⟩ := hx.tensor_iso g g
      have := hxs (g * g)
      have : Simple (x g ⊗ x g) := Simple.of_iso t
      exact smul_left_injective k (id_nonzero (x g ⊗ x g)) (h'.symm.trans hs)
    intro g
    rcases hcases g with rfl | rfl
    · rw [key 1 1]
      · simp [VecG.sVecCocycle_braid, VecG.zsign]
      · rw [hx1, one_smul, braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
    · rw [key (ofAdd 1) (-1)]
      · simp [VecG.sVecCocycle_braid, VecG.zsign]
      · rw [hxa]
        exact ObjectProperty.hom_ext _ hβ
  obtain ⟨G, hGb, hGt, hGe⟩ := VecG.isBraidedEquivalent_of_diag_eq (MulEquiv.refl _)
    (ζ := VecG.sVecCocycle k) (ζ' := ζ) fun g => Units.ext (hdiag g)
  let G' : (SuperVec k).1 ⥤ VecG k (AbelianThreeCocycle.associator ζ) := G
  let hG' : G'.Braided := hGb
  have : G'.Additive := hGt.additive
  have : G'.Linear k := hGt.linear
  have : G'.IsEquivalence := hGe
  refine ⟨G' ⋙ F ⋙ K.ι, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun W hW => ?_⟩
  have hW' : K W := by
    rintro Y ⟨e⟩
    obtain ⟨i⟩ := hFx (ofAdd 1)
    refine hW Y ⟨G'.objPreimage (VecG.single k _ (ofAdd 1)), ⟨?_⟩⟩
    exact (K.ι.mapIso (F.mapIso (G'.objObjPreimageIso _) ≪≫ i ≪≫ eqToIso hxa)) ≪≫ e.symm
  obtain ⟨Z, ⟨i⟩⟩ : ∃ Z, Nonempty ((G' ⋙ F).obj Z ≅ (⟨W, hW'⟩ : K.FullSubcategory)) :=
    ⟨_, ⟨(G' ⋙ F).objObjPreimageIso _⟩⟩
  exact ⟨Z, ⟨K.ι.mapIso i⟩⟩

end CatLib.TensorCategory
