/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:55:49 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Pentagon.Uniqueness

/-! # Constructing monoidal biequivalences from raw cochains

A raw comparison cochain need not be normalized. The boundary determines
the obstruction, and we normalize the comparison without changing it.
The construction does not impose a common universe on the groups and
the scalar coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed.Pentagon
open CategoryTheory
open scoped Bicategory CategoryTheory.Prod Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {G : Type u} {H : Type w} {A : Type v} [Group G] [Group H] [CommGroup A]

variable {M : Model G A} {N : Model H A} {f : G →* H}


/-- The two-cochain recording the two unit edges of a comparison. -/
def unitCorrection (j : G → G → G → A) (a b : G) : A := j 1 1 b / j a 1 1

/-- A normalized comparison in the same two-cochain gauge orbit. -/
def correct (j : G → G → G → A) (a b c : G) : A :=
  j a b c / associatorCoboundary (unitCorrection j) a b c

@[simp] theorem correct_normalized (j : G → G → G → A) (n : IsNormalizedAssociator j) :
    correct j = j := by
  funext a b c
  simp [correct, unitCorrection, associatorCoboundary, n.left, n.right]

theorem normalized_correct (j : G → G → G → A) (n : Normalized (fourCoboundary j)) :
    IsNormalizedAssociator (correct j) := by
  have hk : fourCoboundary (correct j) = fourCoboundary j := boundary_div j _
  have nk : Normalized (fourCoboundary (correct j)) := hk.symm ▸ n
  have e : j 1 1 1 = 1 := by simpa [fourCoboundary, mul_assoc] using n.one_left 1 1 1
  have middle (a b : G) : correct j a 1 b = 1 := by
    have h := n.one_second a 1 b
    simp only [fourCoboundary, mul_one, one_mul, div_eq_one] at h
    have m : j a 1 b = j a 1 1 * j 1 1 b :=
      mul_left_cancel (a := j a 1 b) (h.symm.trans (by ac_rfl))
    simp [correct, associatorCoboundary, unitCorrection, e, m, div_eq_mul_inv, mul_assoc,
      mul_comm, mul_left_comm]
  exact ⟨fun a b => by simpa [fourCoboundary, middle] using nk.one_left 1 a b,
    middle, fun a b => by simpa [fourCoboundary, middle] using nk.one_right a b 1⟩

/-- Normalize the specified three-cochain, then use it as an actual comparison. -/
def Gauge.ofRaw (j : G → G → G → A)
    (h : ∀ a b c d, M.scalar a b c d =
      N.scalar (f a) (f b) (f c) (f d) * fourCoboundary j a b c d) : Gauge M N f := by
  have e (a b c d : G) : fourCoboundary j a b c d =
      M.scalar a b c d / N.scalar (f a) (f b) (f c) (f d) := by
    rw [h,mul_div_cancel_left]
  have n := M.normalized
  have p := N.normalized
  have nj : Normalized (fourCoboundary j) := by
    constructor <;> intros <;> simp [e, n.one_left, n.one_second, n.one_third,
      n.one_right, p.one_left, p.one_second, p.one_third, p.one_right]
  have hk : fourCoboundary (correct j) = fourCoboundary j := boundary_div j _
  exact Gauge.ofCochain (normalized_correct j nj) (by rw [hk]; exact h)

/-- The lift of a normalized cochain uses exactly that cochain. -/
theorem Gauge.ofRaw_scalar (j : G → G → G → A) (n : IsNormalizedAssociator j)
    (h : ∀ a b c d, M.scalar a b c d =
      N.scalar (f a) (f b) (f c) (f d) * fourCoboundary j a b c d) :
    (Gauge.ofRaw (M := M) (N := N) (f := f) j h).iso.scalar = j :=
  correct_normalized j n

/-- A degree map lifts precisely when the ratio of the two pentagonators
is the ordinary four-coboundary of some three-cochain. -/
theorem gauge_iff_cochain (M : Model G A) (N : Model H A) (f : G →* H) :
    Nonempty (Gauge M N f) ↔ ∃ j : G → G → G → A, ∀ a b c d,
      M.scalar a b c d = N.scalar (f a) (f b) (f c) (f d) * fourCoboundary j a b c d := by
  constructor
  · rintro ⟨F⟩
    exact ⟨F.iso.scalar,F.boundary⟩
  · rintro ⟨j,h⟩
    exact ⟨Gauge.ofRaw j h⟩

namespace MonoidalBiequivalence

/-- A group isomorphism equipped with a coherent comparison is a monoidal
biequivalence of the scalar skeletons. -/
def ofGauge (e : G ≃* H) (F : Gauge M N e.toMonoidHom) : MonoidalBiequivalence M N :=
  ⟨e.toMonoidHom,F,(relabel_biequivalence_iff A _).mpr e.bijective⟩

/-- Lift an arbitrary, possibly unnormalized, cochain witnessing the
required change of pentagon along a group isomorphism. -/
def ofRelabelling (e : G ≃* H) (j : G → G → G → A)
    (h : ∀ a b c d, M.scalar a b c d =
      N.scalar (e a) (e b) (e c) (e d) * fourCoboundary j a b c d) : MonoidalBiequivalence M N :=
  ofGauge e (Gauge.ofRaw j h)

/-- A four-coboundary induces an actual monoidal biequivalence over the identity. -/
def ofCoboundary {L : Model G A} (j : G → G → G → A) (h : ∀ a b c d,
    M.scalar a b c d = L.scalar a b c d * fourCoboundary j a b c d) :
    MonoidalBiequivalence M L :=
  ofRelabelling (MulEquiv.refl G) j h

/-- Composition pastes the two comparison modifications componentwise. -/
def comp {K : Type*} [Group K] {L : Model K A} (E : MonoidalBiequivalence M N)
    (F : MonoidalBiequivalence N L) : MonoidalBiequivalence M L :=
  ofGauge (E.iso.trans F.iso) (E.gauge.comp F.gauge)

end MonoidalBiequivalence

/-- The classification by group isomorphism and cochain holds even when
the groups and coefficients live in unrelated universes. -/
theorem classification_cochains (M : Model G A) (N : Model H A) :
    Nonempty (MonoidalBiequivalence M N) ↔
    ∃ (e : G ≃* H) (j : G → G → G → A), ∀ a b c d,
      M.scalar a b c d = N.scalar (e a) (e b) (e c) (e d) * fourCoboundary j a b c d :=
  ⟨fun ⟨E⟩ => ⟨E.iso,E.gauge.iso.scalar,E.gauge.boundary⟩,
    fun ⟨e,j,h⟩ => ⟨MonoidalBiequivalence.ofRelabelling e j h⟩⟩

end CatLib.TwoCategory.Pointed.Pentagon
