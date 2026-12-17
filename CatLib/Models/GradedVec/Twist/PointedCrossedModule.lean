/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:14:50 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.PicardStabilizer
public import CatLib.GroupTheory.DoubleIsometry
public import CatLib.GroupTheory.CrossedModuleTransport
public import CatLib.FusionCategory.Center.BraidedInduction

/-! # The autoequivalence crossed module of a braided pointed fusion category -/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open CategoryTheory MonoidalCategory FusionCenter GradedVec TwistedGradedVec
open scoped Classical
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
  centerRigid braid PointedPicard.finiteCharacters pointedDouble
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
universe u
variable {G k : Type u} [CommGroup G] [Field k] [Finite G]
  [IsAlgClosed k] [CharZero k] (a : cocycles G kˣ)
local notation "L" => GradedVec.line k
local notation "Z" => Center (Vec a)
local notation "I" => Center.ofBraided (Vec a)
local notation "J" => reverseBraided (A := Vec a)
local notation "Q" => form a

theorem induction_coordinates (g : BraidedAutEquivClass k (Vec a)) :
    (doubleOrthogonalEquiv a (braidedInductionHom k (Vec a) g)).val =
      PointedPicard.lift G kˣ (orthogonalEquiv a g).val := by
  induction g using Quotient.inductionOn with
  | _ F =>
    let P := F.equiv.functor
    let T := linearMapEquivalence (k := k) P
    let t := (gradingMarking a).autEquiv_iso F
    let w := (doubleMarking a).autEquiv_iso T
    apply PointedPicard.eq_lift
    · intro z
      exact (gradingMarking a).unique
        (((Center.forget (Vec a)).mapIso (w z).some).symm ≪≫ (t z.1).some)
    · intro x
      exact (doubleMarking a).unique ((w (x,1)).some.symm ≪≫
        T.equiv.functor.mapIso (positive_pair a x).some.symm ≪≫ positiveTransport P (L x) ≪≫
        (I).mapIso (t x).some ≪≫ (positive_pair a _).some)

/-- Corollary 4.8 for the pointed category. The two groups are groups of
braided autoequivalence classes, and the subgroup uses tensor trivializations. -/
def autoCrossedModule :
    CrossedModule (BraidedAutEquivClass.trivialOn k (I)) (BraidedAutEquivClass k (Vec a)) :=
  (PointedPicard.crossedModule (Q)).transport (stabilizerEquiv a) (orthogonalEquiv a)

theorem action_conjugation (g : BraidedAutEquivClass k (Vec a))
    (m : BraidedAutEquivClass.trivialOn k (I)) :
    ((autoCrossedModule a).action g m).val =
      braidedInductionHom k (Vec a) g * m.val * (braidedInductionHom k (Vec a) g)⁻¹ := by
  apply (doubleOrthogonalEquiv a).injective
  apply Subtype.ext
  rw [map_mul,map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,
    induction_coordinates]
  have h : stabilizerEquiv a ((autoCrossedModule a).action g m) =
      PointedPicard.conjugate (orthogonalEquiv a g) (stabilizerEquiv a m) :=
    (stabilizerEquiv a).apply_symm_apply _
  exact (congrArg Subtype.val h).trans (PointedPicard.conjugate_val _ _)

theorem boundary_coordinates (m : BraidedAutEquivClass.trivialOn k (I)) :
    orthogonalEquiv a ((autoCrossedModule a).boundary m) =
      PointedPicard.boundary (Q) (stabilizerEquiv a m) :=
  (orthogonalEquiv a).apply_symm_apply _

/-- Equation (57). On the negative section the equivalence restricts to
the boundary, up to a monoidal natural isomorphism. -/
theorem boundary_restriction (F : LinearBraidedEquivalence k (Z) (Z))
    (h : BraidedAutEquivClass.of F ∈ BraidedAutEquivClass.trivialOn k (I))
    (T : LinearBraidedEquivalence k (Vec a) (Vec a))
    (t : (autoCrossedModule a).boundary ⟨BraidedAutEquivClass.of F,h⟩ = BraidedAutEquivClass.of T) :
    MonoidallyIsomorphic ((J) ⋙ F.equiv.functor) (T.equiv.functor ⋙ J) := by
  let m : BraidedAutEquivClass.trivialOn k (I) := ⟨BraidedAutEquivClass.of F,h⟩
  have e : orthogonalEquiv a (BraidedAutEquivClass.of T) =
      PointedPicard.boundary (Q) (stabilizerEquiv a m) := t ▸ boundary_coordinates a m
  have lines (x : G) :
      Nonempty (F.equiv.functor.obj ((J).obj (L x)) ≅ (J).obj (T.equiv.functor.obj (L x))) := by
    let i := (negative_pair a x).some
    have z := (doubleMarking a).autEquiv_iso F (PointedPicard.negative (Q) x)
    let y := (orthogonalEquiv a (BraidedAutEquivClass.of T)).val x
    have eq : ((doubleMarking a).autEquiv (BraidedAutEquivClass.of F)).val
        (PointedPicard.negative (Q) x) = PointedPicard.negative (Q) y := by
      unfold y
      rw [e]
      exact PointedPicard.on_negative (stabilizerEquiv a m) x
    rw [eq] at z
    exact ⟨F.equiv.functor.mapIso i ≪≫ z.some ≪≫ (negative_pair a y).some.symm ≪≫
      (J).mapIso ((gradingMarking a).autEquiv_iso T x).some.symm⟩
  let R := T.reverse
  let := reverseBraiding (Vec a)
  let : (I).Additive := ⟨by intros; exact Center.ext _ _ rfl⟩
  let : (I).Linear k := ⟨by intros; exact Center.ext _ _ rfl⟩
  exact monoidal_of_lines a ((I) ⋙ F.equiv.functor) (R.equiv.functor ⋙ I) lines

end CatLib.AbelianThreeCocycle
