/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:12:34 +08:00
-/
module

public import CatLib.TensorCategory.Extension.Intertwiners
public import CatLib.TensorCategory.Extension.Lift
public import Mathlib.Algebra.Torsor.Defs

/-! # Classes of coherent comparisons and twisted second cohomology

After the third obstruction vanishes, fix any representatives and a
base multiplication system. The choices of coherent comparisons modulo
monoidal intertwiners are parametrized by `H²(G, Aut⊗(𝟭 C))`. Changing
the base changes the coordinates. The classification uses multiplication
and unit squares for the actual action functors.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false

namespace BraidedAutEquivClass.Representatives
universe u v
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C] {G : Type (max u v)} [Group G]
  {ρ : G →* BraidedAutEquivClass k C} (R : Representatives ρ)

/-- Associative pairwise comparisons on the chosen representatives. -/
abbrev Coherent := {m : R.Comparisons // m.Associative}

/-- The third obstruction vanishes exactly when the space of coherent comparison
maps on `R` is inhabited. -/
theorem nonempty_coherent_iff : Nonempty R.Coherent ↔ obstruction₃ ρ = 0 := by
  rw [obstruction₃_eq_zero_iff R]
  exact ⟨fun ⟨x⟩ => ⟨x.val,x.property⟩, fun ⟨x,h⟩ => ⟨⟨x,h⟩⟩⟩

namespace Coherent

variable {R} (m : R.Coherent)

/-- Realize a chosen system as a braided categorical action. -/
def lift : Lift ρ := m.property.lift

/-- The cohomology coordinate of `n` relative to a base system `m`. -/
def coordinate (n : R.Coherent) : groupCohomology (twistedCoefficients (coefficients ρ)) 2 :=
  (m.property.ratio_cocycle n.property).cohomologyClass

/-- Every twisted two-cocycle changes an associative system into another. -/
def twist {j : G → G → TensorIdentityAut C} (hj : IsTwistedTwoCocycle (coefficients ρ) j) :
    R.Coherent :=
  ⟨m.val.twist j, ((m.val.related_twist j).associative_iff m.property).mpr hj⟩

/-- The coordinate of the twist by `j` is the class of `j`. -/
theorem coordinate_twist {j : G → G → TensorIdentityAut C} (hj : IsTwistedTwoCocycle (coefficients ρ) j) :
    m.coordinate (m.twist hj) = hj.cohomologyClass := by
  have eq := (m.val.related_ratio (m.val.twist j)).unique (m.val.related_twist j)
  apply (IsTwistedTwoCocycle.cohomologyClass_eq_iff _ hj).mpr
  refine ⟨1, fun a b => ?_⟩
  change m.val.ratio (m.val.twist j) a b * 1 = j a b * (coefficients ρ a 1 * 1)
  simp [eq]

/-- Changing the origin from `m` to `n` translates coordinates by `[n/m]`. -/
theorem coordinate_add (n p : R.Coherent) :
    m.coordinate n + n.coordinate p = m.coordinate p := by
  symm
  apply IsTwistedTwoCocycle.cohomologyClass_mul
  apply (m.val.related_ratio p.val).unique
  intro a b X
  rw [n.val.related_ratio p.val a b X, m.val.related_ratio n.val a b X,
    Pi.mul_apply, Pi.mul_apply, TensorIdentityAut.mul_app, Category.assoc]

@[simp] theorem coordinate_self : m.coordinate m = 0 :=
  add_left_cancel ((m.coordinate_add m m).trans (add_zero _).symm)

/-- The coordinate map is onto all of Mathlib's `H²`. -/
theorem coordinate_surjective : Function.Surjective m.coordinate := by
  intro ξ
  obtain ⟨j,hj,rfl⟩ := exists_twistedTwoCocycle_of_class _ ξ
  exact ⟨m.twist hj, m.coordinate_twist hj⟩

/-- Two systems have the same coordinate iff there is a family of monoidal
natural isomorphisms intertwining both multiplication and the derived units. -/
theorem coordinate_eq_iff (n p : R.Coherent) :
    m.coordinate n = m.coordinate p ↔ Comparisons.Isomorphic n.val p.val :=
  (IsTwistedTwoCocycle.cohomologyClass_eq_iff _ _).trans
    (Comparisons.isomorphic_iff m.val n.property p.property).symm

/-- The equivalence relation is stated using monoidal intertwiners, independently
of whether a base system has already been selected. -/
def isomorphism (R : Representatives ρ) : Setoid R.Coherent where
  r n p := Comparisons.Isomorphic n.val p.val
  iseqv := {
    refl n := (n.coordinate_eq_iff n n).mp rfl
    symm := fun {n p} h => (n.coordinate_eq_iff p n).mp ((n.coordinate_eq_iff n p).mpr h).symm
    trans := fun {n p q} h j => (n.coordinate_eq_iff n q).mp
      (((n.coordinate_eq_iff n p).mpr h).trans ((n.coordinate_eq_iff p q).mpr j)) }

/-- Classification of coherent comparison maps, with the origin specified by `m`. -/
def classification : Quotient (isomorphism R) ≃
    groupCohomology (twistedCoefficients (coefficients ρ)) 2 :=
  (Quotient.congr (Equiv.refl R.Coherent)
    (show ∀ x y, (isomorphism R).r x y ↔ (Setoid.ker m.coordinate).r x y from
      fun x y => (m.coordinate_eq_iff x y).symm)).trans
    (Setoid.quotientKerEquivOfSurjective _ m.coordinate_surjective)

@[simp] theorem classification_mk (n : R.Coherent) :
    m.classification (Quotient.mk (isomorphism R) n) = m.coordinate n := rfl

/-- The torsor of multiplication choices. Its action is twisting the multiplication
maps by two-cocycles, as seen in `vadd_mk`. -/
@[instance_reducible] def torsor : AddTorsor (groupCohomology (twistedCoefficients (coefficients ρ)) 2)
    (Quotient (isomorphism R)) where
  nonempty := ⟨Quotient.mk _ m⟩
  vadd ξ n := m.classification.symm (ξ + m.classification n)
  vsub n p := m.classification n - m.classification p
  zero_vadd := by
    intro n
    change m.classification.symm (0 + m.classification n) = n
    simp
  add_vadd := by
    intro ξ η n
    change m.classification.symm (ξ + η + m.classification n) =
      m.classification.symm (ξ + m.classification (m.classification.symm (η + m.classification n)))
    simp [add_assoc]
  vsub_vadd' := by
    intro n p
    change m.classification.symm (m.classification n - m.classification p + m.classification p) = n
    simp
  vadd_vsub' := by
    intro ξ n
    change m.classification (m.classification.symm (ξ + m.classification n)) - m.classification n = ξ
    simp

/-- Intrinsically, `[p] -ᵥ [n]` is the class of the ratio of their comparisons. -/
theorem vsub_mk (p n : R.Coherent) :
    letI := m.torsor
    Quotient.mk (isomorphism R) p -ᵥ Quotient.mk (isomorphism R) n = n.coordinate p := by
  change m.coordinate p - m.coordinate n = _
  rw [← m.coordinate_add n p, add_sub_cancel_left]

/-- The action of `[j]` on any system is realized by postcomposition by `j(a,b)`.
In particular this formula is independent of the origin `m`. -/
theorem vadd_mk (n : R.Coherent) {j : G → G → TensorIdentityAut C}
    (hj : IsTwistedTwoCocycle (coefficients ρ) j) :
    letI := m.torsor
    hj.cohomologyClass +ᵥ Quotient.mk (isomorphism R) n =
      Quotient.mk (isomorphism R) (n.twist hj) := by
  change m.classification.symm (hj.cohomologyClass + m.coordinate n) = _
  apply m.classification.injective
  rw [Equiv.apply_symm_apply, classification_mk, ← m.coordinate_add n (n.twist hj),
    coordinate_twist, add_comm]

end Coherent

/-- With `O₃(ρ) = 0`, the classes of choices are noncanonically equivalent to
`H²(G, Aut⊗(𝟭 C))`, for the coefficient action induced by `ρ`. -/
theorem classification_of_vanishing (h : obstruction₃ ρ = 0) :
    Nonempty (Quotient (Coherent.isomorphism R) ≃
      groupCohomology (twistedCoefficients (coefficients ρ)) 2) := by
  obtain ⟨m⟩ := R.nonempty_coherent_iff.mpr h
  exact ⟨m.classification⟩

end BraidedAutEquivClass.Representatives
end CatLib
