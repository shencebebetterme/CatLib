/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:04:13 +08:00
-/
module

public import CatLib.GroupTheory.AbelianTraceGeneral
public import CatLib.GroupTheory.AbelianTraceSurjective

/-! # Pullbacks in abelian third cohomology

The diagonal is natural for arbitrary label maps. Equality with a pulled
back class thus amounts to one scalar test in each degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
variable {G H J A : Type*} [CommGroup G] [CommGroup H] [CommGroup J] [CommGroup A]

def pullHom (f : G →* H) : cocycles H A →* cocycles G A where
  toFun := pull f
  map_one' := rfl
  map_mul' _ _ := rfl

def pullFormHom (f : G →* H) : quadraticForms H A →* quadraticForms G A where
  toFun := pullForm f
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem pull_boundary (f : G →* H) (j : H → H → A) :
    pull f (boundary H A j) = boundary G A (fun x y => j (f x) (f y)) := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  funext a b c
  change associatorCoboundary j (f a) (f b) (f c) =
    associatorCoboundary (fun x y => j (f x) (f y)) a b c
  simp only [associatorCoboundary, map_mul]

def pullClass (f : G →* H) : Cohomology H A →* Cohomology G A :=
  QuotientGroup.map _ _ (pullHom f) (by
    rintro _ ⟨j,rfl⟩
    exact ⟨_, (pull_boundary f j).symm⟩)

@[simp] theorem pullClass_mk (f : G →* H) (v : cocycles H A) :
    pullClass f (QuotientGroup.mk v) = QuotientGroup.mk (pull f v) := rfl

@[simp] theorem trace_pullClass (f : G →* H) (z : Cohomology H A) :
    trace G A (pullClass f z) = pullForm f (trace H A z) := by
  induction z using QuotientGroup.induction_on with
  | H v => rfl

@[simp] theorem pullClass_id (z : Cohomology G A) : pullClass (.id G) z = z := by
  apply trace_injective
  rw [trace_pullClass]
  rfl

theorem pullClass_comp (f : G →* H) (g : H →* J) (z : Cohomology J A) :
    pullClass (g.comp f) z = pullClass f (pullClass g z) := by
  apply trace_injective
  rw [trace_pullClass, trace_pullClass, trace_pullClass]
  rfl

theorem class_eq_pullClass_iff (f : G →* H) (v : cocycles G A) (w : cocycles H A) :
    (QuotientGroup.mk v : Cohomology G A) = pullClass f (QuotientGroup.mk w) ↔
      ∀ a, v.val.2 a a = w.val.2 (f a) (f a) :=
  class_eq_iff_diagonal v (pull f w)

theorem class_eq_pullClass_iff_gauge (f : G →* H) (v : cocycles G A) (w : cocycles H A) :
    (QuotientGroup.mk v : Cohomology G A) = pullClass f (QuotientGroup.mk w) ↔
      ∃ j, v = pull f w * boundary G A j :=
  (class_eq_pullClass_iff f v w).trans (exists_gauge_iff v (pull f w)).symm

end CatLib.AbelianThreeCocycle
