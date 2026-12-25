/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:51:46 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.Fibre


/-! # When does the full fibre equal ordinary cohomology?

The full fibre is the set of stabilizer orbits. It agrees canonically
with additive cohomology exactly when the stabilizer acts trivially.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {E : CosimplicialObject (AlgCat.{u} R)} {m n : ℕ}
  (h : CommutativeTo n E) (t : m ≤ n)

theorem compare_eq (x y : H E (m+1)) :
    compare h t x = compare h t y ↔ ∃ c : Stabilizer h t, residual h t c x = y := by
  obtain ⟨a,rfl⟩ := cls_surjective E _ x
  obtain ⟨b,rfl⟩ := cls_surjective E _ y
  rw [compare_cls, compare_cls, forget_eq]
  exact gauge_iff_orbit h t a b

/-- Evaluate the linear action. -/
@[instance_reducible] def action : MulAction (Stabilizer h t) (H E (m+1)) :=
  MulAction.compHom _ (residual h t)

/-- Orbits of the undeformed stabilizer in additive cohomology. -/
def orbitSetoid : Setoid (H E (m+1)) :=
  letI := action h t
  MulAction.orbitRel (Stabilizer h t) _

theorem orbit_iff (x y : H E (m+1)) :
    orbitSetoid h t x y ↔ compare h t x = compare h t y := by
  let := action h t
  exact (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff).trans
    ((compare_eq h t y x).symm.trans eq_comm)

/-- The fibre of reduction on gauge classes is the orbit set. -/
def fibreEquiv : Quotient (orbitSetoid h t) ≃ Fibre h t :=
  Equiv.ofBijective (Quotient.lift (compare h t) (fun x y => (orbit_iff h t x y).mp)) (by
    constructor
    · intro a b e
      induction a using Quotient.inductionOn with | _ x =>
      induction b using Quotient.inductionOn with | _ y =>
      exact Quotient.sound ((orbit_iff h t x y).mpr e)
    · intro y
      obtain ⟨x,rfl⟩ := compare_surjective h t y
      exact ⟨Quotient.mk _ x, rfl⟩)

@[simp] theorem fibreEquiv_apply (x : H E (m+1)) :
    fibreEquiv h t (Quotient.mk _ x) = compare h t x := rfl

theorem compare_bijective_iff : Function.Bijective (compare h t) ↔
    ∀ c : Stabilizer h t, ∀ x : H E (m+1), residual h t c x = x := by
  constructor
  · intro e c x
    exact (e.1 ((compare_eq h t x _).mpr ⟨c, rfl⟩)).symm
  · intro e
    refine ⟨?_,compare_surjective h t⟩
    intro x y p
    obtain ⟨c,rfl⟩ := (compare_eq h t x y).mp p
    exact (e c x).symm

/-- A central face product gives no additional identification. -/
theorem residual_trivial (d : m+1 ≤ cutoff n) (c : Stabilizer h t) (x : H E (m+1)) :
    residual h t c x = x := by
  obtain ⟨a,rfl⟩ := cls_surjective E _ x
  rw [residual_cls]
  apply congrArg (cls E _)
  apply Subtype.ext
  rw [onCycles_apply]
  apply exp_injective E
  have p := act_by_lift h t c a.val
  rw [(product_commute (central_faces (unitBound h) d) (evens m) _ _).eq,
    ← map_product, ← map_product, even_diagonal h t, odd_diagonal h t] at p
  exact mul_right_cancel p.symm

/-- In particular the full comparison holds through degree n, and also
through n+1 when n ≥ 3. -/
def fullEquiv (d : m+1 ≤ cutoff n) : H E (m+1) ≃ Fibre h t :=
  Equiv.ofBijective (compare h t) ((compare_bijective_iff h t).mpr (residual_trivial h t d))

@[simp] theorem fullEquiv_cls (d : m+1 ≤ cutoff n) (x : Z E (m+1)) :
    fullEquiv h t d (cls E _ x) = forget h t (cocycleEquiv E _ x) :=
  compare_cls h t x

end CatLib.Cosimplicial.Tangent
