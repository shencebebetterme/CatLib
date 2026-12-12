module

public import CatLib.TensorCategory.Pivotal.DiagramTraceTensor

/-!
# Spherical evaluation with a movable cut

A cut records the exposed endomorphism and the side on which to take
its trace. Allowed changes are moving the cut past a coupon, reversing
its orientation by duality, closing part of a tensor block and moving
the exterior region across an edge. These moves are specified on the
morphisms of a pivotal category. They concern cuts of closed diagrams
and do not assert completeness for embedded graphs.

See Barrett–Westbury, *Spherical categories*, on invariance under
moving an edge through the point at infinity.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- A closed planar diagram cut across a label `X` exposes an endomorphism
`f : X ⟶ X`. The constructor names refer to the two pivotal trace conventions. -/
inductive TraceCut (C : Type*) [Category* C] where
  | left {X : C} (f : X ⟶ X)
  | right {X : C} (f : X ⟶ X)

namespace TraceCut
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  (p : PivotalStructure C)

/-- Close the chosen cut to get an endomorphism of `𝟙_ C`. -/
def eval : TraceCut C → (𝟙_ C ⟶ 𝟙_ C)
  | left f => p.leftTrace f
  | right f => p.rightTrace f

/-- Local cut changes on a diagram interpreted in `C`. The two block
reductions replace a strand of type `X ⊗ Y` by one exposed factor. -/
inductive Move : TraceCut C → TraceCut C → Prop where
  | cyclic {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) : Move (left (f ≫ g)) (left (g ≫ f))
  | dual {X : C} (f : X ⟶ X) : Move (right f) (left (rightAdjointMate f))
  | closeRight {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) :
      Move (left f) (left (p.closeRight f))
  | closeLeft {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) :
      Move (right f) (right (p.closeLeft f))
  | exterior {X : C} (f : X ⟶ X) : Move (left f) (right f)

/-- A finite chain of cut changes, allowing inverses of all the moves. -/
abbrev Related := Relation.EqvGen (Move p)

variable {p} {a b : TraceCut C}

/-- Each generator preserves `eval p` when the pivot is trace-spherical. -/
theorem Move.eval_eq (h : p.IsTraceSpherical) (m : Move p a b) :
    eval p a = eval p b := by
  cases m with
  | cyclic f g => exact pivotalEndTrace_cyclic p f g
  | dual f => exact p.rightTrace_eq_leftTrace_mate f
  | closeRight f => exact (p.leftTrace_closeRight f).symm
  | closeLeft f => exact (p.rightTrace_closeLeft f).symm
  | exterior f => exact h f

/-- A spherical evaluation is independent of any sequence of the listed cuts. -/
theorem eval_eq (h : p.IsTraceSpherical) (m : Related p a b) :
    eval p a = eval p b := by
  induction m with
  | rel _ _ s => exact s.eval_eq h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

/-- Trace sphericity is exactly invariance under the generated cut relation. -/
theorem invariant_iff (p : PivotalStructure C) :
    (∀ a b : TraceCut C, Related p a b → eval p a = eval p b) ↔ p.IsTraceSpherical := by
  refine ⟨fun h X f => h (.left f) (.right f) ?_, fun h _ _ m => eval_eq h m⟩
  exact Relation.EqvGen.rel _ _ (.exterior f)

/-- Evaluate a cut class `[a] ↦ eval p a`. -/
def evaluate (h : p.IsTraceSpherical) : Quot (Move p) → (𝟙_ C ⟶ 𝟙_ C) :=
  Quot.lift (eval p) fun _ _ m => m.eval_eq h

@[simp] theorem evaluate_mk (h : p.IsTraceSpherical) (a : TraceCut C) :
    evaluate h (Quot.mk _ a) = eval p a := rfl

end TraceCut
end CatLib
