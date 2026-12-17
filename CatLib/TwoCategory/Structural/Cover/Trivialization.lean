/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:13:52 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Cover.Extension
public import CatLib.TwoCategory.Structural.Rigidity.Torsion
public import CatLib.TwoCategory.Pointed.Pentagon.Lift
public import CatLib.TwoCategory.Pointed.Pentagon.Inclusion

/-! # Finite covers for scalar pentagonators

Décoppet, *Drinfeld Centers and Morita Equivalence Classes of Fusion
2-Categories*, Lemmas 4.2.3–4.2.4. The case proved here is the ordinary
group case, with a scalar four-cocycle. The field may have positive
characteristic. A table of roots of unity gives a finite abelian kernel.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Structural
open Pointed Pointed.Pentagon
universe u v
variable {G : Type u} {k : Type v} [Group G] [Field k]

/-- A finite abelian-kernel cover, with a primitive on the covering group. -/
structure Resolution (π : G → G → G → G → kˣ) where
  E : Type (max u v)
  [group : Group E]
  [finite : Finite E]
  p : E →* G
  onto : Function.Surjective p
  kernel_comm (x y : p.ker) : x*y = y*x
  j : E → E → E → kˣ
  boundary (a b c d : E) : π (p a) (p b) (p c) (p d) = fourCoboundary j a b c d

attribute [instance] Resolution.group Resolution.finite

namespace Resolution

section Table
variable [Fintype G]

/-- Regard a root-valued table as a cocycle *in* the finite coefficient group. -/
def rootTwist (t : Rigidity.Data G k) :
    Twist G (↥(rootsOfUnity (Fintype.card G) k)) where
  value := t.val
  law a b c d e := Subtype.ext (t.property.1 a b c d e)
  norm := ⟨fun a b c => Subtype.ext (t.property.2.one_left a b c),
    fun a b c => Subtype.ext (t.property.2.one_second a b c),
    fun a b c => Subtype.ext (t.property.2.one_third a b c),
    fun a b c => Subtype.ext (t.property.2.one_right a b c)⟩

/-- Pull back the comparison cochain along the surjection and multiply
it by the explicit finite-coefficient primitive. -/
def fromTable {π : G → G → G → G → kˣ} (t : Rigidity.Data G k)
    (v : G → G → G → kˣ) (e : ∀ a b c d, π a b c d =
      Rigidity.values G k t.val a b c d * fourCoboundary v a b c d) : Resolution π := by
  let D := rootTwist t
  letI : NeZero (Fintype.card G) := ⟨Fintype.card_pos.ne'⟩
  let u : D.Cover → D.Cover → D.Cover → kˣ := fun a b c => D.primitive a b c
  refine ⟨D.Cover, D.projection, D.onto, D.kernel_comm,
    fun a b c => u a b c * v (D.projection a) (D.projection b) (D.projection c), ?_⟩
  intro a b c d
  rw [e, fourCoboundary_mul]
  apply congrArg₂ (· * ·)
  · exact congrArg Subtype.val (D.boundary a b c d)
  · simp only [fourCoboundary, map_mul]

end Table

variable {π : G → G → G → G → kˣ}

/-- Any scalar four-cocycle over an algebraically closed field becomes
a coboundary after a finite extension of its group of degrees. -/
theorem exists_resolution [Finite G] [IsAlgClosed k] (h : IsFourCocycle π) :
    Nonempty (Resolution π) := by
  let := Fintype.ofFinite G
  let := rootableByUnitsOfIsAlgClosed k
  obtain ⟨ρ, r, n, pow, j, eq⟩ := Rigidity.exists_root_representative h
  let t : Rigidity.Table G k := fun a b c d => ⟨ρ a b c d, pow a b c d⟩
  exact ⟨fromTable ⟨t, r, n⟩ j eq⟩

/-- A nonzero class cannot be trivialized by a split cover. -/
theorem nonsplit {H K : Type u} [Group H] [Field K] {ω : H → H → H → H → Kˣ}
    (R : Resolution ω) (h : IsFourCocycle ω) (e : h.cohomologyClass ≠ 0)
    (s : H →* R.E) : ¬Function.RightInverse s R.p := by
  intro v
  apply e
  apply h.cohomologyClass_eq_zero_iff.mpr
  refine ⟨fun a b c => R.j (s a) (s b) (s c), ?_⟩
  intro a b c d
  simpa only [fourCoboundary, map_mul, v _] using R.boundary (s a) (s b) (s c) (s d)

variable {M : Model G kˣ} (R : Resolution M.scalar)

/-- The inverse primitive is the tensor comparison from the *untwisted*
source. Its unitalization preserves the four-coboundary. -/
def monoidal : Gauge (Model.trivial R.E kˣ) M R.p := by
  apply Gauge.ofRaw (fun a b c => (R.j a b c)⁻¹)
  intro a b c d
  rw [R.boundary, fourCoboundary_inv, mul_inv_cancel]
  rfl

/-- Surjectivity of the underlying pseudofunctor holds even on the
nose, before any completion. -/
theorem surjective :
    Function.Surjective (relabel kˣ R.p).obj := by
  rintro ⟨g⟩
  obtain ⟨x, rfl⟩ := R.onto g
  exact ⟨⟨x⟩, rfl⟩

/-- A monoidal, surjective presentation by a finite untwisted skeleton. -/
theorem presentation [Finite G] [IsAlgClosed k] (N : Model G kˣ) :
    ∃ T : Resolution N.scalar,
      Nonempty (Gauge (Model.trivial T.E kˣ) N T.p) ∧
        Function.Surjective (relabel kˣ T.p).obj := by
  obtain ⟨T⟩ := exists_resolution N.cocycle
  exact ⟨T, ⟨monoidal T⟩, surjective T⟩

end Resolution
end CatLib.TwoCategory.Structural
