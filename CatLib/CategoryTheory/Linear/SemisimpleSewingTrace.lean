module

public import CatLib.CategoryTheory.Linear.SemisimpleSewing
public import CatLib.FusionCategory.Dimension.NormalizedTrace
public import CatLib.FusionCategory.IsotypicTracePairing
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# The inverse tensor of the categorical trace pairing

The trace of a composite pairs `Hom(X,Y)` with `Hom(Y,X)`. A resolution
of `X` and bases of `Hom(Sᵢ,Y)` compute its inverse. Each simple channel
has weight `dim(Sᵢ)⁻¹`, as in the trace-dual basis of EGNO §8.20.
A natural isomorphism `Id ≅ (−)ᘁᘁ` suffices for the argument. One can
in particular take the pivot of a spherical fusion category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory Limits Module CatLib.FusionCenter
open scoped TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    (p : 𝟭 C ≅ doubleDual C) {X Y : C}

/-- The bilinear form `(f,g) ↦ tr_X(f ≫ g)` determined by `p`. -/
def tracePairing (X Y : C) : (X ⟶ Y) →ₗ[k] Dual k (Y ⟶ X) :=
  (Linear.comp (S := k) X Y X).compr₂ (comparisonTrace k p X)

theorem tracePairing_apply (f : X ⟶ Y) (g : Y ⟶ X) :
    tracePairing k p X Y f g = comparisonTrace k p X (f ≫ g) := rfl

theorem tracePairing_flip (X Y : C) :
    (tracePairing k p X Y).flip = tracePairing k p Y X := by
  ext f g
  exact comparisonTrace_cyclic k p g f

variable [IsAlgClosed k]

section Coordinates
variable {I : Type*} [Fintype I] {s : I → SimpleClass C}
    (π : ∀ a, X ⟶ (s a).rep) (ι : ∀ a, (s a).rep ⟶ X)
    (total : ∑ a, π a ≫ ι a = 𝟙 X)
    {J : I → Type*} [∀ a, Fintype (J a)]
    (b : ∀ a, Basis (J a) k ((s a).rep ⟶ Y))

include total in
/-- Expand `f` using the trace-dual projection of each basis vector.
The summand `a` and the multiplicity index `j` are independent. -/
theorem tracePairing_expansion (f : X ⟶ Y) :
    ∑ a, ∑ j, tracePairing k p X Y f
        (traceDualBasis k (s a) (p.app (s a).rep) (b a) j ≫ ι a) • (π a ≫ b a j) = f := by
  have coeff (a : I) (j : J a) :
      tracePairing k p X Y f (traceDualBasis k (s a) (p.app (s a).rep) (b a) j ≫ ι a) =
        (b a).repr (ι a ≫ f) j := by
    rw [tracePairing_apply, ← Category.assoc, comparisonTrace_cyclic, ← Category.assoc]
    exact traceDualBasis_pair k (s a) (p.app (s a).rep) (b a) (ι a ≫ f) j
  simp_rw [coeff, ← Linear.comp_smul, ← Preadditive.comp_sum, Basis.sum_repr, ← Category.assoc]
  rw [← Preadditive.sum_comp, total, Category.id_comp]

end Coordinates

theorem tracePairing_injective (X Y : C) : Function.Injective (tracePairing k p X Y) := by
  obtain ⟨n, s, ⟨e⟩⟩ := (IsMultifusionCategory.semisimple (k := k) X).exists_rep_decomposition
  have expand := tracePairing_expansion k p (s := s) (summandπ e) (summandι e)
    (summand_total e) (fun a => Module.finBasis k ((s a).rep ⟶ Y))
  intro f g h
  exact (expand f).symm.trans (by rw [h, expand g])

theorem tracePairing_bijective (X Y : C) : Function.Bijective (tracePairing k p X Y) := by
  have bound (A B : C) : finrank k (A ⟶ B) ≤ finrank k (B ⟶ A) := by
    simpa only [Subspace.dual_finrank_eq] using
      LinearMap.finrank_le_finrank_of_injective (tracePairing_injective k p A B)
  have h := tracePairing_injective k p X Y
  refine ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp h⟩
  rw [Subspace.dual_finrank_eq]
  exact le_antisymm (bound X Y) (bound Y X)

/-- Both maps to dual spaces induced by `(f,g) ↦ tr_X(f ≫ g)` are bijections. -/
instance tracePairing_isPerfPair (X Y : C) : (tracePairing k p X Y).IsPerfPair where
  bijective_left := tracePairing_bijective k p X Y
  bijective_right := by rw [tracePairing_flip]; exact tracePairing_bijective k p Y X

/-- Contract `g ⊗ h` against a forward map `f` to obtain `tr_X(f ≫ g) • h`. -/
def traceContraction (X Y : C) :
    ((Y ⟶ X) ⊗[k] (X ⟶ Y)) ≃ₗ[k] ((X ⟶ Y) →ₗ[k] (X ⟶ Y)) :=
  TensorProduct.congr (tracePairing k p X Y).flip.toPerfPair (LinearEquiv.refl k _) ≪≫ₗ
    dualTensorHomEquiv k _ _

@[simp] theorem traceContraction_tmul (g : Y ⟶ X) (h f : X ⟶ Y) :
    traceContraction k p X Y (g ⊗ₜ[k] h) f = tracePairing k p X Y f g • h := by
  simp [traceContraction]

/-- The canonical tensor in `Hom(Y,X) ⊗ Hom(X,Y)` whose contraction is the identity. -/
def inverseTraceTensor (X Y : C) : (Y ⟶ X) ⊗[k] (X ⟶ Y) :=
  (traceContraction k p X Y).symm LinearMap.id

@[simp] theorem contract_inverseTraceTensor (X Y : C) :
    traceContraction k p X Y (inverseTraceTensor k p X Y) = LinearMap.id :=
  LinearEquiv.apply_symm_apply _ _

/-- Formula for the inverse tensor in any resolution and bases. Each
projection on a simple channel is scaled by `dim(Sᵢ)⁻¹`. -/
theorem inverseTraceTensor_eq_sum {I : Type*} [Fintype I] {s : I → SimpleClass C}
    (π : ∀ a, X ⟶ (s a).rep) (ι : ∀ a, (s a).rep ⟶ X)
    (total : ∑ a, π a ≫ ι a = 𝟙 X)
    {J : I → Type*} [∀ a, Fintype (J a)] (b : ∀ a, Basis (J a) k ((s a).rep ⟶ Y)) :
    inverseTraceTensor k p X Y =
      ∑ a, ∑ j, (quantumDimension k (p.hom.app (s a).rep))⁻¹ •
        ((projectionOfBasis k (s a) (b a) j ≫ ι a) ⊗ₜ[k] (π a ≫ b a j)) := by
  apply (traceContraction k p X Y).injective
  rw [contract_inverseTraceTensor]
  ext f
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.id_apply,
    traceContraction_tmul]
  simpa only [traceDualBasis, Linear.smul_comp, map_smul, smul_eq_mul, smul_smul, Iso.app_hom] using
    (tracePairing_expansion k p π ι total b f).symm

end CatLib.Semisimple
