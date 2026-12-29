/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:07:55 +08:00
-/
module

public import CatLib.Classification.InvariantEquivalence
public import CatLib.CategoryTheory.Semisimple.SimpleClasses
public import CatLib.HopfAlgebra.Quantum.HighestWeight.RepresentationRing
public import CatLib.CategoryTheory.Semisimple.HomMultiplicity

/-! # Simple classes and tensor multiplicities in the ordinary type-one category

We identify the dominant integral weights with the categorical simple classes.
The coefficient of a highest-weight class in a tensor product is the dimension
of the space of intertwiners from its highest-weight representation.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.FiniteTypeOne

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open GrothendieckRing ModuleRep
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

universe u
variable {k I : Type u} [Field k] [Fintype I] {D : Datum k I}
  (hq : ¬ IsOfFinOrder D.q) (hD : D.IsFiniteType)

omit [Fintype I] in
theorem locallyFinite :
    letI := abelian D hq
    LocallyFinite k (FiniteTypeOne D) := by
  let := abelian D hq
  have := preservesFiniteLimits D hq
  have := preservesFiniteColimits D hq
  exact LocallyFinite.of_faithful_exact k (ordinaryTypeOne D).ι

omit [Fintype I] in
/-- Rigidity and the scalar endomorphism ring of the unit are inherited from
all finite-dimensional representations of the Drinfeld–Jimbo algebra. -/
@[instance_reducible] def tensorCategory : TensorCategory k (FiniteTypeOne D) := by
  let := FiniteModuleRep.rigidCategory (hasBijectiveAntipode D)
  have := FiniteModuleRep.isTensorCategory (hasBijectiveAntipode D)
  let := abelian D hq
  let := (closed D hq).rigidCategory
  have := locallyFinite hq
  let : IsMultitensorCategory k (FiniteTypeOne D) := {}
  let : IsTensorCategory k (FiniteTypeOne D) := {
    unit_scalars := (bijective_algebraMap_end_map_iff k (ordinaryTypeOne D).ι
      (ordinaryTypeOne D).fullyFaithfulι (𝟙_ (FiniteTypeOne D))).mp
        (IsTensorCategory.unit_scalars (k := k) (C := FiniteModuleRep k (U D))) }
  exact TensorCategory.ofExisting k _

instance highestObject_simple (x : {m : I → ℤ // 0 ≤ m}) : Simple (highestObject hq hD x) where
  mono_isIso_iff_nonzero {Y} f _ := by
    let := abelian D hq
    have := preservesFiniteLimits D hq
    let F := (ordinaryTypeOne D).ι ⋙ FiniteModuleRep.forget k (U D)
    have := highestSimple_simple hD hq x.val
    constructor
    · intro hi hz
      have e : 𝟙 (highestObject hq hD x) = 0 := by
        calc
          _ = inv f ≫ f := (IsIso.inv_hom_id f).symm
          _ = inv f ≫ 0 := congrArg (inv f ≫ ·) hz
          _ = _ := comp_zero
      have := IsSimpleModule.nontrivial (U D) (highestSimple D x.val)
      obtain ⟨v, hv⟩ := exists_ne (0 : highestSimple D x.val)
      exact hv (congrArg (fun t : highestObject hq hD x ⟶ highestObject hq hD x => (F.map t).hom v) e)
    · intro hn
      let L : Action Y.obj.ρ →ₗ[U D] highestSimple D x.val :=
        { toFun := fun v => f.hom.hom.hom ((Action.of Y.obj.ρ).symm v)
          map_add' := by intros; simp
          map_smul' := fun a v => f.hom.comm a _ }
      have hl : L ≠ 0 := by
        intro e
        apply hn
        apply F.map_injective
        rw [F.map_zero]
        exact ModuleCat.hom_ext (LinearMap.ext fun v => LinearMap.congr_fun e (Action.of _ v))
      have hs := LinearMap.surjective_of_ne_zero hl
      have : Epi (F.map f) :=
        (ModuleCat.epi_iff_surjective _).mpr hs
      have := isIso_of_mono_of_epi (F.map f)
      exact isIso_of_reflects_iso f F

theorem highestObject_iso_iff {x y : {m : I → ℤ // 0 ≤ m}} :
    Nonempty (highestObject hq hD x ≅ highestObject hq hD y) ↔ x = y := by
  refine ⟨fun ⟨e⟩ => (highest_independent hq hD).injective (of_iso e), ?_⟩
  rintro rfl
  exact ⟨Iso.refl _⟩

variable [IsAlgClosed k] (h₂ : (2 : k) ≠ 0)

include hD h₂ in
theorem semisimple (X : FiniteTypeOne D) :
    letI := abelian D hq
    IsFiniteSemisimple X := by
  let := abelian D hq
  obtain ⟨n, z, e⟩ := exists_decomposition hq hD h₂ X
  exact ⟨n, fun i => highestObject hq hD (z i), fun i => inferInstance, e⟩

include h₂ in
theorem exists_highestObject_iso (X : FiniteTypeOne D) [Simple X] :
    ∃ x, Nonempty (highestObject hq hD x ≅ X) := by
  let := abelian D hq
  obtain ⟨n, z, ⟨e⟩⟩ := exists_decomposition hq hD h₂ X
  let S := fun i => highestObject hq hD (z i)
  obtain ⟨i, h⟩ : ∃ i, biproduct.ι S i ≫ e.inv ≠ 0 := by
    by_contra! h
    have hz : e.inv = 0 := biproduct.hom_ext' _ _ fun i => by rw [comp_zero]; exact h i
    exact id_nonzero X (by rw [← e.hom_inv_id, hz, comp_zero])
  have := isIso_of_hom_simple h
  exact ⟨z i, ⟨asIso (biproduct.ι S i ≫ e.inv)⟩⟩

/-- The categorical simple classes are parametrised by dominant integral weights. -/
def simpleClassEquiv : {x : I → ℤ // 0 ≤ x} ≃ SimpleClass (FiniteTypeOne D) :=
  SimpleClass.equivOfRepresentatives (highestObject hq hD) (fun _ => inferInstance)
    (fun _ _ => (highestObject_iso_iff hq hD).mp) fun X _ => by
      obtain ⟨x,⟨i⟩⟩ := exists_highestObject_iso hq hD h₂ X
      exact ⟨x,⟨i.symm⟩⟩

/-- Recover the dominant weight of a simple object by the class equivalence. -/
def highestWeight (S : FiniteTypeOne D) [Simple S] : I → ℤ :=
  ((simpleClassEquiv hq hD h₂).symm (SimpleClass.of S)).val

/-- On simple objects the highest weight is a complete invariant. Its image
is the set of dominant integral weights. -/
theorem classifiedBy_highestWeight :
    ClassifiedBy (isIsomorphicSetoid (ObjectProperty.FullSubcategory (Simple : ObjectProperty (FiniteTypeOne D))))
      (fun S => letI := S.property; highestWeight hq hD h₂ S.obj) (fun x => 0 ≤ x) :=
  ClassifiedBy.ofEquiv (simpleClassEquiv hq hD h₂).symm (fun _ => rfl)

@[simp] theorem simpleClassEquiv_apply (x : {m : I → ℤ // 0 ≤ m}) :
    simpleClassEquiv hq hD h₂ x = SimpleClass.of (highestObject hq hD x) := rfl

/-- Recover the coordinate of an actual object by Schur's lemma. -/
theorem highestBasis_repr_of (X : FiniteTypeOne D) (x : {m : I → ℤ // 0 ≤ m}) :
    (highestBasis hq hD h₂).repr (of X) x = Module.finrank k (highestObject hq hD x ⟶ X) := by
  classical
  let := abelian D hq
  have := locallyFinite hq
  have := LocallyFinite.hom_finite (k := k) (C := FiniteTypeOne D)
  obtain ⟨n, z, ⟨e⟩⟩ := exists_decomposition hq hD h₂ X
  rw [Semisimple.finrank_hom_of_iso_biproduct e, of_iso e, of_biproduct, map_sum,
    Finsupp.finsetSum_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← highestBasis_apply hq hD h₂, Module.Basis.repr_self, Finsupp.single_apply]
  simp [highestObject_iso_iff, eq_comm]

include h₂ in
/-- The tensor-product multiplicity as a dimension of intertwiners, evaluated
directly in the integral group ring of the weight lattice. -/
theorem finrank_hom_tensor (x y z : {m : I → ℤ // 0 ≤ m}) :
    (Module.finrank k (highestObject hq hD z ⟶ highestObject hq hD x ⊗ highestObject hq hD y) : ℤ) =
      (D.weylAlternant (x.val + D.rho) * D.weylCharacter y.val).coeff (z.val + D.rho) := by
  rw [← highestBasis_repr_of hq hD h₂, of_tensor, tensor_multiplicity]

include hq hD h₂ in
theorem hasSimpleBiproducts : HasSimpleBiproducts (FiniteTypeOne D) := by
  let := abelian D hq
  exact ⟨fun X => (hasSimpleBiproduct_iff X).mpr (semisimple hq hD h₂ X)⟩

include hD h₂ in
/-- Formal characters distinguish isomorphism classes of actual representations. -/
theorem formalCharacter_eq_iff (X Y : FiniteTypeOne D) :
    formalCharacter hq X = formalCharacter hq Y ↔ Nonempty (X ≅ Y) := by
  let := abelian D hq
  have := locallyFinite hq
  have := AdmitsLocallyFinite.ofExisting k (C := FiniteTypeOne D)
  have := hasSimpleBiproducts hq hD h₂
  rw [← characterRingHom_of, ← characterRingHom_of,
    (characterRingHom_injective hq hD h₂).eq_iff]
  refine ⟨fun h => TensorCategory.nonempty_iso_of_finrank_hom_eq k (fun i => ?_),
    fun ⟨e⟩ => of_iso e⟩
  obtain ⟨x, ⟨e⟩⟩ := exists_highestObject_iso hq hD h₂ i.rep
  rw [← (Linear.homCongr k e (Iso.refl X)).finrank_eq,
    ← (Linear.homCongr k e (Iso.refl Y)).finrank_eq]
  exact Int.ofNat_inj.mp (by rw [← highestBasis_repr_of hq hD h₂,
    ← highestBasis_repr_of hq hD h₂, h])

include hq hD h₂ in
/-- Tensor products commute up to isomorphism. -/
theorem nonempty_tensor_iso (X Y : FiniteTypeOne D) : Nonempty (X ⊗ Y ≅ Y ⊗ X) := by
  rw [← formalCharacter_eq_iff hq hD h₂, formalCharacter_tensor,
    formalCharacter_tensor, _root_.mul_comm]

end CatLib.QuantumGroup.FiniteTypeOne
