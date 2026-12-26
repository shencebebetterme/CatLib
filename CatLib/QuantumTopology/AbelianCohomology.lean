/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:06:08 +08:00
-/
module

public import CatLib.GroupTheory.AbelianTracePullback
public import Canon.GroupCohomology.AbelianCohomologyComap
public import Canon.Algebra.QuadraticForm.MulQuadraticForms
import Canon.GroupCohomology.AbelianCohomology.Proofs

/-! # The two models of abelian third cohomology (R605–606)

The pentagon and hexagons agree on the nose. The two formulas for a
coboundary differ by a rearrangement of factors. The comparison respects
both regrading and evaluation on the diagonal.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology
open AbelianThreeCocycle groupCohomology
set_option backward.isDefEq.respectTransparency false

variable {G H A : Type*} [CommGroup G] [CommGroup H] [CommGroup A]

theorem abelianLaws_iff (ω : G → G → G → A) (c : G → G → A) :
    Laws ω c ↔ IsAbelianMulCocycle₃ ω c :=
  ⟨fun h => ⟨h.pentagon, h.hexagon_right, h.hexagon_left⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

variable (G A) in
def abelianCocycles : cocycles G A ≃* mulAbelianCocycles₃ G A where
  toFun v := ⟨v.val, (abelianLaws_iff _ _).mp v.property⟩
  invFun v := ⟨v.val, (abelianLaws_iff _ _).mpr v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable (G A) in
def forms : quadraticForms G A ≃* mulQuadraticForms G A where
  toFun q := ⟨q.val, q.property⟩
  invFun q := ⟨q.val, q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem abelianCocycles_boundary (j : G → G → A) :
    abelianCocycles G A (boundary G A j) = mulAbelianCoboundary₃ j := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  funext a b c
  change associatorCoboundary j a b c = j b c / j (a*b) c * j a (b*c) / j a b
  simp only [associatorCoboundary, div_eq_mul_inv, mul_inv]
  ac_rfl

theorem abelianCocycles_range :
    (boundary G A).range.map (abelianCocycles G A) = mulAbelianCoboundaries₃ G A := by
  ext ζ
  constructor
  · rintro ⟨_,⟨j,rfl⟩,rfl⟩
    exact ⟨j, (abelianCocycles_boundary j).symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,⟨j,rfl⟩, abelianCocycles_boundary j⟩

variable (G A) in
def abelianCohomology : Cohomology G A ≃* mulAbelianCohomology₃ G A :=
  QuotientGroup.congr _ _ (abelianCocycles G A) abelianCocycles_range

@[simp] theorem abelianCohomology_mk (v : cocycles G A) :
    abelianCohomology G A (QuotientGroup.mk v) = QuotientGroup.mk (abelianCocycles G A v) := rfl

@[simp] theorem abelianCohomology_pullClass (f : G →* H) (z : Cohomology H A) :
    abelianCohomology G A (pullClass f z) =
      mulAbelianCohomology₃.comap f (abelianCohomology H A z) := by
  induction z using QuotientGroup.induction_on with
  | H v => rfl

/-- The upstream Eilenberg–Mac Lane equivalence is exactly CatLib's
trace after identifying both quotient groups and both groups of forms. -/
theorem abelianTrace_comparison (G k : Type*) [CommGroup G] [Field k] [IsAlgClosed k] :
    ∃ e : mulAbelianCohomology₃ G kˣ ≃* mulQuadraticForms G kˣ,
      (∀ (ζ : mulAbelianCocycles₃ G kˣ) (a : G),
        (e (QuotientGroup.mk ζ)).val a = ζ.val.2 a a) ∧
      (abelianCohomology G kˣ).trans e = (traceEquivUnits G k).trans (forms G kˣ) := by
  obtain ⟨e,h⟩ := exists_mulAbelianCohomology₃_mulEquiv_quadraticForms_proved k G
  refine ⟨e,h, MulEquiv.ext fun z => ?_⟩
  induction z using QuotientGroup.induction_on with
  | H v => exact Subtype.ext (funext (h (abelianCocycles G kˣ v)))

end CatLib.QuantumTopology
