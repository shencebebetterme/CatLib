/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.SignTwist
public import CatLib.Models.FiniteGroupRepresentations.Parity
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.Tactic.Module

@[expose] public section
/-! # Tannakian and super-Tannakian categories -/

universe w v u

open CategoryTheory CatLib
open MonoidalCategory TensorProduct

namespace FDRep

variable {k : Type w} [Field k]
variable {G : Type w} [Group G] {u : G}

/-- A central element acts on each representation by an equivariant map. -/
abbrev parity (z : G) (hz : z ∈ Subgroup.center G)
    (M : FDRep k G) : M ⟶ M :=
  (Tannaka.centralAction (FGModuleCat k) z (Subgroup.mem_center_iff.mp hz)).hom.app M

/-- The flip of tensor factors with a sign `-1` where both factors are negated by the central
element. The formula divides by `2`, so it is the zero map if `2 = 0` in the field. -/
noncomputable def superBraiding (z : G) (hz : z ∈ Subgroup.center G)
    (M N : FDRep k G) : M ⊗ N ⟶ N ⊗ M :=
  Parity.sign k (parity z hz M) (parity z hz N) ≫ (β_ M N).hom

/-- Expand the projectors into the commuting parity involutions. -/
theorem superBraiding_eq_signTwist (z : G) (hz : z ∈ Subgroup.center G) (M N : FDRep k G) :
    superBraiding z hz M N =
      TensorCategory.signTwist k (parity z hz M) (parity z hz N) ≫ (β_ M N).hom := by
  rw [superBraiding, TensorCategory.parity_sign_eq_signTwist]

/-- Polynomial form of the crossing, also valid in characteristic two. -/
theorem superBraiding_eq_smul (z : G) (hz : z ∈ Subgroup.center G) (M N : FDRep k G) :
    superBraiding z hz M N = (2 : k)⁻¹ •
      ((𝟙 (M ⊗ N) + parity z hz M ▷ N + M ◁ parity z hz N -
        parity z hz M ▷ N ≫ M ◁ parity z hz N) ≫ (β_ M N).hom) := by
  rw [superBraiding_eq_signTwist]
  exact Linear.smul_comp _ _ _ _ _ _

section Grading

variable {z : G}

/-- The operator `(1 + z) / 2`, which projects onto the fixed vectors when `z ^ 2 = 1`. -/
noncomputable def evenPart (z : G) (M : FDRep k G) :
    M →ₗ[k] M :=
  (2 : k)⁻¹ • (LinearMap.id + M.ρ z)

/-- The operator `(1 - z) / 2`, which projects onto the negated vectors when `z ^ 2 = 1`. -/
noncomputable def oddPart (z : G) (M : FDRep k G) :
    M →ₗ[k] M :=
  (2 : k)⁻¹ • (LinearMap.id - M.ρ z)

/-- The signed flip on a pure tensor: the second factor is unchanged next to the even part of the
first, and is acted on by `z` next to the odd part. -/
theorem superBraiding_pure (hz : z ∈ Subgroup.center G)
    (M N : FDRep k G) (m : M) (n : N) :
    (superBraiding z hz M N).hom.hom.hom (m ⊗ₜ[k] n) =
      n ⊗ₜ evenPart z M m + N.ρ z n ⊗ₜ oddPart z M m := by
  rw [superBraiding_eq_smul]
  change (2 : k)⁻¹ • (β_ M N).hom.hom.hom (m ⊗ₜ n + M.ρ z m ⊗ₜ n +
    m ⊗ₜ N.ρ z n - M.ρ z m ⊗ₜ N.ρ z n) = _
  rw [map_sub]
  rw [map_add, map_add]
  change (2 : k)⁻¹ •
    (n ⊗ₜ m + n ⊗ₜ M.ρ z m + N.ρ z n ⊗ₜ m - N.ρ z n ⊗ₜ M.ρ z m) = _
  simp only [oddPart, evenPart, tmul_sub, tmul_add, tmul_smul, LinearMap.id_apply,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]
  module

/-- Two morphisms out of `M ⊗ N` are equal once they agree on pure tensors. -/
theorem ext_pure {M N P : FDRep k G}
    {p q : M ⊗ N ⟶ P}
    (agree : ∀ (m : M) (n : N), p.hom.hom.hom (m ⊗ₜ n) = q.hom.hom.hom (m ⊗ₜ n)) :
    p = q := by
  ext : 2; exact TensorProduct.ext' agree

/-- Composites are evaluated one morphism after the other. -/
theorem comp_eval {M N P : FDRep k G} (p : M ⟶ N) (q : N ⟶ P) (m : M) :
    (p ≫ q).hom.hom.hom m = q.hom.hom.hom (p.hom.hom.hom m) :=
  rfl

/-- Evaluating the identity morphism changes nothing. -/
theorem id_eval {M : FDRep k G} (m : M) :
    (Action.Hom.hom (𝟙 M)).hom.hom m = m :=
  rfl

/-- Taking even or odd parts commutes with every morphism. -/
theorem part_natural {M N : FDRep k G} (p : M ⟶ N) (m : M) :
    p.hom.hom.hom (evenPart z M m) = evenPart z N (p.hom.hom.hom m) ∧
      p.hom.hom.hom (oddPart z M m) = oddPart z N (p.hom.hom.hom m) := by
  have equivariant : p.hom.hom.hom (M.ρ z m) = N.ρ z (p.hom.hom.hom m) :=
    congr($(p.comm z).hom.hom m)
  refine ⟨?_, ?_⟩
  · simp [evenPart, equivariant]
  · simp [oddPart, equivariant]

theorem rho_rho (zz : z ^ 2 = 1) (M : FDRep k G) (m : M) :
    M.ρ z (M.ρ z m) = m := by
  have square : M.ρ z * M.ρ z = 1 := by
    rw [← map_mul, ← pow_two, zz, map_one]
  exact LinearMap.congr_fun square m

/-- Even parts are fixed by `z`, and odd parts are negated. -/
theorem rho_part (zz : z ^ 2 = 1) (M : FDRep k G) (m : M) :
    M.ρ z (evenPart z M m) = evenPart z M m ∧
      M.ρ z (oddPart z M m) = -oddPart z M m := by
  refine ⟨?_, ?_⟩ <;>
    simp only [oddPart, evenPart, map_sub, map_add, map_smul, rho_rho zz, LinearMap.id_apply,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply] <;>
    module

/-- Each vector is the sum of its even part and its odd part. -/
theorem part_add {u : G} (M : FDRep k G) [NeZero (2 : k)] (m : M) :
    evenPart u M m + oddPart u M m = m := by
  have one : (2 : k)⁻¹ + (2 : k)⁻¹ = 1 :=
    (two_mul (2 : k)⁻¹).symm.trans (mul_inv_cancel₀ (NeZero.ne (2 : k)))
  calc evenPart u M m + oddPart u M m = ((2 : k)⁻¹ + (2 : k)⁻¹) • m := by
        simp only [oddPart, evenPart, LinearMap.id_apply, LinearMap.sub_apply,
          LinearMap.add_apply, LinearMap.smul_apply]
        module
    _ = m := by rw [one, one_smul]

/-- Taking the same part twice is taking it once, and taking different parts gives zero. -/
theorem part_idem (zz : z ^ 2 = 1) (M : FDRep k G) [NeZero (2 : k)] (m : M) :
    (evenPart z M (evenPart z M m) = evenPart z M m ∧
        oddPart z M (evenPart z M m) = 0) ∧
      evenPart z M (oddPart z M m) = 0 ∧
        oddPart z M (oddPart z M m) = oddPart z M m := by
  obtain ⟨stays, flips⟩ := rho_part zz M m
  have odd_even : oddPart z M (evenPart z M m) = 0 := by
    simp only [oddPart, LinearMap.id_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      stays, sub_self, smul_zero]
  have even_odd : evenPart z M (oddPart z M m) = 0 := by
    simp only [evenPart, LinearMap.id_apply, LinearMap.add_apply, LinearMap.smul_apply,
      flips, add_neg_cancel, smul_zero]
  have sum_even := part_add (u := z) M (evenPart z M m)
  have sum_odd := part_add (u := z) M (oddPart z M m)
  rw [odd_even, add_zero] at sum_even
  rw [even_odd, zero_add] at sum_odd
  exact ⟨⟨sum_even, odd_even⟩, even_odd, sum_odd⟩

/-- Acting by `z` beforehand does not affect the even part, and negates the odd part. -/
theorem part_rho (zz : z ^ 2 = 1) (M : FDRep k G) (m : M) :
    evenPart z M (M.ρ z m) = evenPart z M m ∧
      oddPart z M (M.ρ z m) = -oddPart z M m := by
  refine ⟨?_, ?_⟩ <;>
    simp only [oddPart, evenPart, rho_rho zz, LinearMap.id_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply] <;>
    module

/-- The signed flip is undone by the signed flip in the other direction. -/
theorem superBraiding_comp (zz : z ^ 2 = 1) (M : FDRep k G) [NeZero (2 : k)]
    (hz : z ∈ Subgroup.center G) (N : FDRep k G) :
    superBraiding z hz M N ≫ superBraiding z hz N M =
      𝟙 (M ⊗ N) := by
  exact (Tannaka.groupParity (FGModuleCat k) z (Subgroup.mem_center_iff.mp hz)
    ((pow_two z).symm.trans zz)).cross_square k M N

/-- The first hexagon: moving `M` past `N ⊗ P` is moving it past `N`, then past `P`. -/
theorem superBraiding_tensor (zz : z ^ 2 = 1) (M : FDRep k G) [NeZero (2 : k)]
    (hz : z ∈ Subgroup.center G) (N P : FDRep k G) :
    (α_ M N P).hom ≫
        superBraiding z hz M (N ⊗ P) ≫ (α_ N P M).hom =
      superBraiding z hz M N ▷ P ≫
        (α_ N M P).hom ≫ N ◁ superBraiding z hz M P :=
  (Tannaka.groupParity (FGModuleCat k) z (Subgroup.mem_center_iff.mp hz)
    ((pow_two z).symm.trans zz)).cross_hexagon k M N P

/-- The signed flip as an isomorphism. -/
noncomputable def superFlip (zz : z ^ 2 = 1) (M : FDRep k G) [NeZero (2 : k)]
    (hz : z ∈ Subgroup.center G) (N : FDRep k G) :
    M ⊗ N ≅ N ⊗ M :=
  (Tannaka.representationSymmetry k z (Subgroup.mem_center_iff.mp hz)
    ((pow_two z).symm.trans zz)).braiding M N

/-- The second hexagon, obtained by inverting the first one for `P` and `M ⊗ N`. -/
theorem tensor_superBraiding (zz : z ^ 2 = 1) (M : FDRep k G) [NeZero (2 : k)]
    (hz : z ∈ Subgroup.center G) (N P : FDRep k G) :
    (α_ M N P).inv ≫
        superBraiding z hz (M ⊗ N) P ≫ (α_ P M N).inv =
      M ◁ superBraiding z hz N P ≫
        (α_ M P N).inv ≫ superBraiding z hz M P ▷ N :=
  (Tannaka.representationSymmetry k z (Subgroup.mem_center_iff.mp hz)
    ((pow_two z).symm.trans zz)).hexagon_reverse M N P

end Grading

/-- The category underlying `Rep(G, u)`: the same representations under a new name, so that the
signed flip can be their symmetry without disturbing the one on `FDRep`. -/
@[nolint unusedArguments]
def Super (K : Type w) [Field K] (H : Type w) [Group H] (_z : H) :
    Type (w + 1) :=
  FDRep K H

namespace Super

instance : LargeCategory (Super k G u) :=
  inferInstanceAs (LargeCategory (FDRep k G))

instance : Preadditive (Super k G u) :=
  inferInstanceAs (Preadditive (FDRep k G))

instance : Linear k (Super k G u) :=
  inferInstanceAs (Linear k (FDRep k G))

instance : MonoidalCategory (Super k G u) :=
  inferInstanceAs (MonoidalCategory (FDRep k G))

variable [NeZero (2 : k)] [hz : Fact (u ∈ Subgroup.center G)]
variable [zz : Fact (u ^ 2 = 1)]

/-- The signed flip makes `Rep(G, u)` a symmetric category. -/
noncomputable instance instSymmetricCategory :
    SymmetricCategory (Super k G u) :=
  Tannaka.representationSymmetry k u (Subgroup.mem_center_iff.mp hz.out)
    ((pow_two u).symm.trans zz.out)

end Super

end FDRep

namespace CategoryTheory

variable (K : Type w) [Field K]
variable (C : Type u) [Category.{v} C]
variable [Preadditive C] [Linear K C]
variable [MonoidalCategory C] [BraidedCategory C]

/-- A braided linear category `C` is Tannakian when it is equivalent, by a linear braided monoidal
functor, to the finite-dimensional representations of some finite group with the ordinary flip as
braiding. For a braided fusion category over an algebraically closed field of characteristic zero,
this is the same as having a fibre functor that makes it neutral Tannakian
(`CategoryTheory.isTannakian_iff_exists_isNeutralTannakian`); over other fields the two can differ.

Convention: `C` is any braided `k`-linear monoidal category, `k` any field; the source has a symmetric fusion category (being symmetric follows) over an algebraically closed field of characteristic 0. In characteristic 2 `ℤ/2`-graded spaces are not Tannakian. The group lives in the universe of `k`.

See more: eno-weakly-group-theoretical p.4 -/
def IsTannakian : Prop :=
  ∃ (H : Type w) (_ : Group H) (_ : Finite H),
    ∃ (E : C ≌ FDRep K H) (_ : E.functor.Braided),
      E.functor.Linear K

end CategoryTheory
