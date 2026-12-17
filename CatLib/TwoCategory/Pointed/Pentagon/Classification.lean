/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:47:50 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Pentagon.Gauge

/-! # Classification of strictly unital pointed scalar skeletons

With the scalar group fixed, monoidal biequivalences of the skeletal
models correspond to group isomorphisms matching the fourth cohomology
classes. With degrees fixed, the quotient by gauges is in bijection
with the entire ordinary fourth group cohomology.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed.Pentagon
open CategoryTheory
open scoped Bicategory CategoryTheory.Prod Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {G : Type u} {H : Type w} {A : Type v} [Group G] [Group H] [CommGroup A]

/-- A monoidal relabelling with an underlying biequivalence of bicategories.
The choice of comparison modification is part of the witness. -/
structure MonoidalBiequivalence (M : Model G A) (N : Model H A) where
  degree : G →* H
  gauge : Gauge M N degree
  equivalence : IsBiequivalence (relabel A degree)

namespace MonoidalBiequivalence
variable {M : Model G A} {N : Model H A} (E : MonoidalBiequivalence M N)

/-- Forget the tensorator and comparison modification. -/
def underlying : TwoCategory.Biequivalence (Vertex G A) (Vertex H A) :=
  ⟨relabel A E.degree, E.equivalence⟩

/-- The group isomorphism is extracted from the underlying categorical equivalence. -/
def iso : G ≃* H :=
  MulEquiv.ofBijective E.degree ((relabel_biequivalence_iff A _).mp E.equivalence)

/-- Reverse both the degree isomorphism and the comparison 2-cells. -/
def inverse : MonoidalBiequivalence N M where
  degree := E.iso.symm.toMonoidHom
  gauge := Gauge.inverse (e := E.iso) E.gauge
  equivalence := (relabel_biequivalence_iff A _).mpr E.iso.symm.bijective

end MonoidalBiequivalence

section Classes
variable {G H A : Type u} [Group G] [Group H] [CommGroup A]
  (M : Model G A) (N : Model H A)

/-- For a specified degree map, the obstruction to a coherent monoidal lift
is exactly the difference of cohomology classes after pullback. -/
theorem gauge_iff (f : G →* H) : Nonempty (Gauge M N f) ↔
    M.cocycle.cohomologyClass = (pullback_cocycle N.cocycle f).cohomologyClass := by
  rw [class_eq_iff M.cocycle M.normalized _ (N.normalized.pullback f)]
  exact ⟨fun ⟨F⟩ => ⟨F.iso.scalar, F.normalized, F.boundary⟩,
    fun ⟨_,n,h⟩ => ⟨Gauge.ofCochain n h⟩⟩

/-- Relabelling classification with the coefficient group fixed. -/
theorem classification : Nonempty (MonoidalBiequivalence M N) ↔
    ∃ e : G ≃* H, M.cocycle.cohomologyClass =
      (pullback_cocycle N.cocycle e.toMonoidHom).cohomologyClass := by
  constructor
  · rintro ⟨E⟩
    exact ⟨E.iso,(gauge_iff M N E.degree).mp ⟨E.gauge⟩⟩
  · rintro ⟨e, h⟩
    obtain ⟨F⟩ := (gauge_iff M N e.toMonoidHom).mpr h
    exact ⟨⟨_, F, (relabel_biequivalence_iff A _).mpr e.bijective⟩⟩

/-- Fixed-degree classification, with a monoidal equivalence lifting the identity. -/
theorem fixed_iff (M N : Model G A) : Nonempty (Gauge M N (MonoidHom.id G)) ↔
    M.cocycle.cohomologyClass = N.cocycle.cohomologyClass :=
  gauge_iff M N _

/-- The equivalence relation is existence of an actual identity-degree gauge. -/
def gaugeSetoid (G A : Type u) [Group G] [CommGroup A] : Setoid (Model G A) where
  r X Y := Nonempty (Gauge X Y (MonoidHom.id G))
  iseqv := {
    refl := fun X => ⟨Gauge.identity X⟩
    symm := fun {X Y} h => (fixed_iff Y X).mpr ((fixed_iff X Y).mp h).symm
    trans := fun ⟨F⟩ ⟨L⟩ => ⟨F.comp L⟩ }

/-- The gauge quotient is in bijection with `H⁴(G,A)`. This includes
surjectivity for cohomology defined using unnormalized cochains. -/
def gaugeClasses (G A : Type u) [Group G] [CommGroup A] :
    Quotient (gaugeSetoid G A) ≃ groupCohomology (trivialAssociatorCoefficients G A) 4 := by
  let q := Quotient.lift (s := gaugeSetoid G A) (fun M => M.cocycle.cohomologyClass)
    (fun X Y h => (fixed_iff X Y).mp h)
  apply Equiv.ofBijective q
  constructor
  · intro X Y
    induction X using Quotient.inductionOn with | _ X =>
      induction Y using Quotient.inductionOn with | _ Y =>
        intro h
        exact Quotient.sound ((fixed_iff X Y).mpr h)
  · intro ξ
    obtain ⟨_,h,n,e⟩ := normalized_representative ξ
    exact ⟨Quotient.mk _ (Model.twist h n), e⟩

end Classes
end CatLib.TwoCategory.Pointed.Pentagon
