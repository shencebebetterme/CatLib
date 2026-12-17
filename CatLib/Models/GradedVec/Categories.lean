/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.BiproductDuality
public import CatLib.TensorCategory.Semisimple.FusionConstructors
public import CatLib.Models.GradedVec.Finiteness
public import CatLib.Models.GradedVec.LineTensor
public import CatLib.TensorCategory.TensorStructure

/-! # Graded vector spaces as ring, tensor, and fusion categories

For a monoid, convolution is biexact because every short exact sequence of
graded vector spaces splits. A group also supplies the inverse degree of each
homogeneous line. When the group is finite, these lines give finitely many
simple classes. There is no restriction on the characteristic of the field.

`Basic` and `Line` define the objects and homogeneous lines. `Finiteness` classifies
the simples. `Monoidal` restricts convolution to finite-dimensional objects, and
`LineTensor` computes the tensor products of lines used in the proofs below.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CatLib.GradedVec

universe u
variable (k G : Type u) [Field k]

/-- EGNO 4.2.4. Finite-dimensional spaces graded by a monoid form a ring category.
Both tensor functors preserve the splitting of every short exact sequence. -/
instance ringCategory [Monoid G] : RingCategory k (GradedVec k G) where
  unit_scalars := unit_scalars k G
  exact_left X _ h := (h.splittingOfProjective.map (tensorLeft X)).shortExact
  exact_right X _ h := (h.splittingOfProjective.map (tensorRight X)).shortExact

section Group
variable [Group G]

/-- A monoidal structure with the graded-line multiplication law makes the
inverse-degree line a two-sided inverse of every simple object. The argument
works with any associator on this convolution tensor. -/
theorem simple_tensorInvertible [MonoidalCategory (GradedVec k G)]
    (productIso : ∀ g h : G, line k g ⊗ line k h ≅ line k (g * h))
    (unitIso : line k (1 : G) ≅ 𝟙_ (GradedVec k G))
    (X : GradedVec k G) (hX : Simple X) : IsTensorInvertible X := by
  obtain ⟨g, ⟨e⟩⟩ := line_iso_simple k X
  refine ⟨line k g⁻¹, ⟨?_⟩, ⟨?_⟩⟩
  · exact whiskerRightIso e.symm _ ≪≫ productIso g g⁻¹ ≪≫ eqToIso (by rw [mul_inv_cancel]) ≪≫ unitIso
  · exact whiskerLeftIso _ e.symm ≪≫ productIso g⁻¹ g ≪≫ eqToIso (by rw [inv_mul_cancel]) ≪≫ unitIso

/-- EGNO 2.10.14. The degree-`g⁻¹` line pairs with the degree-`g` line:
their products in both orders are the degree-one line. -/
@[instance_reducible] def linePairing (g : G) : ExactPairing (line k g) (line k g⁻¹) :=
  exactPairingOfTensorInverse
    ((lineTensorIso k g g⁻¹) ≪≫ eqToIso (by rw [mul_inv_cancel]) ≪≫ lineUnitIso k G).symm
    ((lineTensorIso k g⁻¹ g) ≪≫ eqToIso (by rw [inv_mul_cancel]) ≪≫ lineUnitIso k G)

/-- Finite homogeneous bases extend the duality of inverse-degree lines to
all finite-dimensional `G`-graded spaces, for any group `G`. -/
instance rigid : RigidCategory (GradedVec k G) :=
  rigidOfSemisimpleInvertibles (semisimple k)
    (simple_tensorInvertible k G (lineTensorIso k) (lineUnitIso k G))

/-- EGNO 4.1.2. Group-graded spaces form a tensor category even for infinite `G`. -/
instance tensorCategory : IsTensorCategory k (GradedVec k G) where
  unit_scalars := unit_scalars k G

/-- EGNO 4.1.2 with trivial cocycle. For a finite group the homogeneous lines
exhaust the simple classes, so `Vec_G` is fusion over every field `k`. -/
instance fusion [Finite G] : IsFusionCategory k (GradedVec k G) :=
  IsFusionCategory.ofSemisimple k _ (semisimple k) (unit_scalars k G)

/-- For a group grading the finiteness hypothesis is sharp: distinct degrees
give nonisomorphic simple lines. -/
theorem fusion_iff_finite : IsFusionCategory k (GradedVec k G) ↔ Finite G := by
  constructor
  · intro h
    have := FiniteAbelianCategory.finite_simples (k := k) (C := GradedVec k G)
    exact Finite.of_equiv _ (simpleClassEquiv k).symm
  · intro h
    exact fusion k G

end Group

section Monoid

variable [Monoid G]

/-! ## The rigidity criterion for a monoid grading -/

/-- Evaluation of a homogeneous line and its right dual is nonzero by the triangle identity.
The unit has degree one, so the dual must contain a degree `h` with `h * g = 1`. -/
theorem exists_left_inverse_of_right_dual (g : G) [HasRightDual (line k g)] :
    ∃ h : G, h * g = 1 := by
  let X := line k g
  let D := Xᘁ
  have nonzero : ε_ X D ≠ 0 := by
    intro zero
    have triangle := ExactPairing.evaluation_coevaluation X D
    rw [zero] at triangle
    have eq := congrArg (fun f ↦ (λ_ X).inv ≫ f ≫ (ρ_ X).hom) triangle
    exact id_nonzero X (by
      simpa only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id,
        MonoidalPreadditive.whiskerLeft_zero, comp_zero, zero_comp] using eq.symm)
  have unit_mem : (1 : G) ∈ support k G (D ⊗ X).obj := by
    by_contra empty
    have isZero := isZero_of_notMem_support (D ⊗ X).obj empty
    have h : ε_ X D ≫ (lineUnitIso k G).inv = 0 := by
      apply hom_ext_to_line k
      exact isZero.eq_of_src _ _
    exact nonzero ((cancel_mono (lineUnitIso k G).inv).1 (by simpa using h))
  obtain ⟨h, _, b, hb, hb'⟩ := support_tensor_subset D.obj X.obj unit_mem
  have : g = b := by
    by_contra ne
    exact not_nontrivial_iff_subsingleton.mpr (line_off k ne) hb
  exact ⟨h, this ▸ hb'⟩

/-- Example 2.10.14. Graded finite-dimensional spaces are rigid precisely when every
element of the grading monoid is invertible. -/
theorem rigid_iff_isUnit : Nonempty (RigidCategory (GradedVec k G)) ↔ ∀ g : G, IsUnit g := by
  constructor
  · rintro ⟨rigid⟩ g
    obtain ⟨h, hg⟩ := exists_left_inverse_of_right_dual k G g
    obtain ⟨l, lh⟩ := exists_left_inverse_of_right_dual k G h
    have eq : l = g := by
      calc l = l * (h * g) := by rw [hg, mul_one]
           _ = g := by rw [← mul_assoc, lh, one_mul]
    exact ⟨⟨g, h, eq ▸ lh, hg⟩, rfl⟩
  · intro units
    let := groupOfIsUnit units
    exact ⟨rigid k G⟩

end Monoid

end CatLib.GradedVec
