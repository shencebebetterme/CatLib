/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 10:19:50 +08:00
-/
module

public import CatLib.TensorCategory.Center.TransparentObjects
public import CatLib.TensorCategory.Center.Dimension
public import CatLib.TensorCategory.Factorization.AutomaticExactness
public import CatLib.TensorCategory.Factorization.Product
public import CatLib.TensorCategory.ExactSequence.Centrality.Trivial

/-! # Factorizability and the Müger center of a braided finite tensor category

Shimizu, Theorem 4.2. The two braided sections intersect in sums of
units precisely when the Müger center is trivial. Their dimensions
already multiply to the dimension of the center, so the finite
factorization criterion identifies their product with the center.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Limits MonoidalCategory FiniteTensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] Abelian.hasFiniteBiproducts

universe u v
variable (k : Type u) [Field k] (C : Type v) [Category.{u} C]
    [FiniteTensorCategory k C] [BraidedCategory C]

local instance sectionAdd {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
    [Preadditive A] [MonoidalPreadditive A] : (Center.ofBraided A).Additive where
  map_add := by intros; exact Center.ext _ _ rfl

theorem section_tensor : IsTensorFunctor k (Center.ofBraided C) := by
  let : PreservesFiniteLimits (Center.ofBraided C ⋙ Center.forget C) :=
    inferInstanceAs (PreservesFiniteLimits (𝟭 C))
  let : PreservesFiniteColimits (Center.ofBraided C ⋙ Center.forget C) :=
    inferInstanceAs (PreservesFiniteColimits (𝟭 C))
  let := preservesFiniteLimits_of_reflects_of_preserves (Center.ofBraided C) (Center.forget C)
  let := preservesFiniteColimits_of_reflects_of_preserves (Center.ofBraided C) (Center.forget C)
  let : (Center.ofBraided C).Faithful := centerOfBraidedFullyFaithful.faithful
  let : (Center.ofBraided C).Linear k := ⟨by intros; exact Center.ext _ _ rfl⟩
  exact { exactSeq := fun _ h => h.map_of_exact _ }

theorem sections_disjoint (nd : IsMugerNondegenerate C) :
    letI := CentralEnd.finiteTensor k C
    FiniteFactorization.Disjoint (k := k) (Center.ofBraided C) (reverseBraided (A := C)) := by
  let := CentralEnd.finiteTensor k C
  rintro Z ⟨X,⟨e⟩⟩ ⟨Y,⟨f⟩⟩
  have h : IsSumOfTensorUnits X := by
    rw [show IsSumOfTensorUnits = _ from nd.symm]
    exact fun V _ => transparent_of_braidedLift_iso (e ≪≫ f.symm) V
  exact (IsSumOfTensorUnits.map (Center.ofBraided C) h).iso e

variable [IsAlgClosed k]

/-- For arbitrary object universes the two sections themselves present the
center as a Deligne product, with the required target universe. -/
theorem exists_factorizable_of_trivialMuger (nd : IsMugerNondegenerate C) :
    ∃ S : DeligneTensorProduct.{u,max v u} k C C (Center C), IsFactorizable k C S := by
  let := CentralEnd.finiteTensor k C
  let : (Center.ofBraided C).Full := centerOfBraidedFullyFaithful.full
  let : (reverseBraided (A := C)).Full := @Functor.FullyFaithful.full _ _ _ _ _
    (@centerOfBraidedFullyFaithful C _ _ (reverseBraiding C))
  let := section_tensor k C
  let : IsTensorFunctor k (reverseBraided (A := C)) := @section_tensor k _ C _ _
    (reverseBraiding C)
  have m := (sections_disjoint k C nd).dimension_matching.2
    ((CentralEnd.globalFPDim_center k C).trans (pow_two _))
  let S := m.product
  exact ⟨S, (isFactorizable_iff_exists_equivalence k C S).mpr
    ⟨CategoryTheory.Equivalence.refl, inferInstanceAs ((𝟭 (Center C)).Linear k),
      ⟨Functor.rightUnitor (pairFunctor C)⟩⟩⟩

theorem factorizable_of_trivialMuger {P : Type (max v u)} [Category.{u} P] [Abelian P] [Linear k P]
    (T : DeligneTensorProduct.{u,max v u} k C C P) (nd : IsMugerNondegenerate C) :
    IsFactorizable k C T := by
  obtain ⟨S,h⟩ := exists_factorizable_of_trivialMuger k C nd
  exact (isFactorizable_iff k C T S).mpr h

variable (C : Type (u+1)) [Category.{u} C] [FiniteTensorCategory k C] [BraidedCategory C]
    {P : Type (u+1)} [Category.{u} P] [Abelian P] [Linear k P]
    (T : DeligneTensorProduct.{u,u+1} k C C P)

theorem isFactorizable_iff_muger_finite : IsFactorizable k C T ↔ IsMugerNondegenerate C :=
  ⟨trivialMuger_of_factorizable k C T,factorizable_of_trivialMuger k C T⟩

/-- Full faithfulness alone detects factorizability for the canonical functor. -/
theorem factorizable_iff_fullyFaithful :
    IsFactorizable k C T ↔ Nonempty (centerLift k C T).FullyFaithful := by
  constructor
  · intro h
    let : (centerLift k C T).IsEquivalence := h
    exact ⟨(centerLift k C T).asEquivalence.fullyFaithfulFunctor⟩
  · rintro ⟨ff⟩
    exact factorizable_of_trivialMuger k C T (trivialMuger_of_fullyFaithful k C T ff)

end CatLib.FusionCenter
