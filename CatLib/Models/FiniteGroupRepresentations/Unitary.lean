/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:30:15 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.UnitaryRep
public import CatLib.FusionCategory.Unitarity.Lifting.CStarOfPositive
public import CatLib.FusionCategory.Unitarity.Lifting.SemisimpleCStarBridge
public import CatLib.CategoryTheory.Linear.BraidedGenerators

/-! # The unitary fusion category of finite group representations

The Hilbert adjoint makes the presented representation category
positive and proper. It respects tensor products, and the associator,
unit constraints and switch of tensor factors are unitary. The
semisimple C*-norm theorem supplies complete norms on all morphism
spaces for exactly this dagger.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory TensorCategory
open scoped InnerProductSpace TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000

namespace UnitaryRep

variable {G : Type} [Group G] [Finite G] {X Y : UnitaryRep G}

/-- Detect a unitary intertwiner using its action on vectors. -/
theorem unitary_of_inner (e : X ≅ Y) (h : ∀ x y : space X,
    ⟪linear e.hom x, linear e.hom y⟫_ℂ = ⟪x,y⟫_ℂ) : IsUnitaryIso e := by
  apply hom_ext
  rw [linear_dagger,eq_comm,LinearMap.eq_adjoint_iff]
  intro x y
  have eq : linear e.hom (linear e.inv x) = x := congrArg (fun f => linear f x) e.inv_hom_id
  rw [← h,eq]

instance proper : IsProperDagger (UnitaryRep G) where
  eq_zero_of_dagger_comp_self {X Y} f h := by
    have p (y : space Y) : linear f (LinearMap.adjoint (linear f) y) = 0 :=
      congrArg (fun g => linear g y) h
    have zero (y : space Y) : LinearMap.adjoint (linear f) y = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ),LinearMap.adjoint_inner_right,p,inner_zero_left]
    apply hom_ext
    apply LinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    change ⟪linear f x, y⟫_ℂ = ⟪0, y⟫_ℂ
    rw [← LinearMap.adjoint_inner_right,zero,inner_zero_left,inner_zero_right]

/-- The scalar of a nonzero adjoint square is the positive ratio of
squared lengths on any vector outside the kernel. -/
theorem positive : IsPositiveDagger (UnitaryRep G) := by
  intro X Y f c ne h
  obtain ⟨x,hx⟩ : ∃ x : space X, linear f x ≠ 0 := by
    by_contra! hz
    exact ne (hom_ext (LinearMap.ext hz))
  have nz : x ≠ 0 := by rintro rfl; exact hx (map_zero _)
  have e : LinearMap.adjoint (linear f) (linear f x) = c • x :=
    congrArg (fun g => linear g x) h
  have eq := LinearMap.adjoint_inner_right (linear f) x (linear f x)
  rw [e,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at eq
  refine ⟨‖linear f x‖ ^ 2 / ‖x‖ ^ 2, div_pos (sq_pos_of_pos (norm_pos_iff.mpr hx))
    (sq_pos_of_pos (norm_pos_iff.mpr nz)),?_⟩
  rw [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_pow]
  exact (eq_div_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nz)))).mpr eq

instance unitaryMonoidal : UnitaryMonoidalCategory (UnitaryRep G) where
  tensor_dagger f g := hom_ext (TensorProduct.adjoint_map (linear f) (linear g))
  associator_unitary X Y Z := by
    apply unitary_of_inner
    have l : linear (α_ X Y Z).hom = (TensorProduct.assoc ℂ (space X) (space Y) (space Z)).toLinearMap := by
      change (α_ ((forget G).obj X) ((forget G).obj Y) ((forget G).obj Z)).hom.hom.hom.hom = _
      rw [Action.associator_hom_hom]
      rfl
    intro x y
    rw [l]
    exact TensorProduct.inner_assoc_assoc (𝕜 := ℂ) (E := space X) (F := space Y) (G := space Z) x y
  leftUnitor_unitary X := by
    apply unitary_of_inner
    have l : linear (λ_ X).hom = (TensorProduct.lid ℂ (space X)).toLinearMap := by
      change (λ_ ((forget G).obj X)).hom.hom.hom.hom = _
      rw [Action.leftUnitor_hom_hom]
      rfl
    intro x y
    rw [l]
    exact TensorProduct.inner_lid_lid (𝕜 := ℂ) (E := space X) x y
  rightUnitor_unitary X := by
    apply unitary_of_inner
    have l : linear (ρ_ X).hom = (TensorProduct.rid ℂ (space X)).toLinearMap := by
      change (ρ_ ((forget G).obj X)).hom.hom.hom.hom = _
      rw [Action.rightUnitor_hom_hom]
      rfl
    intro x y
    rw [l]
    exact TensorProduct.inner_rid_rid (𝕜 := ℂ) (E := space X) x y

/-- The Hilbert adjoint admits complete C*-norms on these morphism
spaces. In particular the construction retains the chosen dagger. -/
instance unitaryFusion : UnitaryFusionCategory (UnitaryRep G) := by
  let := AdmitsFusion.ofExisting ℂ (UnitaryRep G)
  let := isUnitaryFusion_of_isPositiveDagger (positive (G := G))
  let := IsUnitaryFusion.admitsCStarNorm (UnitaryRep G)
  let := AdmitsCStarNorm.toCStarCategory (UnitaryRep G)
  exact UnitaryFusionCategory.ofExisting (UnitaryRep G)

instance symmetric : SymmetricCategory (UnitaryRep G) :=
  SymmetricCategory.ofFullyFaithful (forget G)

instance braided : (forget G).Braided := TensorGenerators.pullBraided (forget G)

/-- The ordinary switch is unitary for the Hilbert tensor metric. -/
theorem braiding_unitary (X Y : UnitaryRep G) : IsUnitaryIso (β_ X Y) := by
  apply unitary_of_inner
  have h : (forget G).map (β_ X Y).hom =
      (β_ ((forget G).obj X) ((forget G).obj Y)).hom := by
    rw [Functor.map_braiding]
    change 𝟙 _ ≫ _ ≫ 𝟙 _ = _
    rw [Category.id_comp,Category.comp_id]
  have l : linear (β_ X Y).hom = (TensorProduct.comm ℂ (space X) (space Y)).toLinearMap := by
    change ((forget G).map (β_ X Y).hom).hom.hom.hom = _
    rw [h]
    rfl
  intro x y
  rw [l]
  exact TensorProduct.inner_comm_comm (𝕜 := ℂ) (E := space X) (F := space Y) x y

/-- Forgetting the invariant inner product preserves the given
symmetric crossing and is a linear tensor equivalence. -/
def braidedEquivalence (G : Type) [Group G] [Finite G] :
    LinearBraidedEquivalence ℂ (UnitaryRep G) (FDRep ℂ G) where
  equiv := equivalence G
  additive := inferInstanceAs (forget G).Additive
  linear := inferInstanceAs ((forget G).Linear ℂ)
  braided := braided

end UnitaryRep

/-- A unitary model for the tensor category of complex representations
of any finite group, on the same object and morphism universes. -/
theorem exists_unitary (G : Type) [Group G] [Finite G] :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : UnitaryFusionCategory D),
      IsTensorEquivalent ℂ D (FDRep ℂ G) :=
  ⟨UnitaryRep G,_,_,((isBraidedEquivalent_iff_nonempty ℂ _ _).mpr
    ⟨UnitaryRep.braidedEquivalence G⟩).isTensorEquivalent⟩

end CatLib.FiniteGroupRepresentations
