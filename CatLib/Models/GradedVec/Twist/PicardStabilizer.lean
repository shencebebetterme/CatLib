/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:11:05 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.MarkedDouble
public import CatLib.TensorCategory.Trivializable
public import CatLib.TensorCategory.Braided.Twist

/-! # The orthogonal description of the trivializable subgroup -/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open CategoryTheory MonoidalCategory FusionCenter GradedVec TwistedGradedVec
open scoped Classical
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
  centerRigid braid PointedPicard.finiteCharacters pointedDouble
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4000
universe u v
variable {G k : Type u} [CommGroup G] [Field k] [Finite G]
  [IsAlgClosed k] [CharZero k] (a : cocycles G kˣ)
local notation "L" => GradedVec.line k
local notation "Z" => Center (Vec a)
local notation "I" => Center.ofBraided (Vec a)
local notation "Q" => form a

omit [CharZero k] in
theorem monoidal_of_lines {D : Type v} [Category.{u} D] [FusionCategory k D] [BraidedCategory D]
    [BraidedCategory (Vec a)] (F T : Vec a ⥤ D) [F.Additive] [F.Linear k] [F.Braided]
    [T.Additive] [T.Linear k] [T.Braided]
    (t : ∀ x : G, Nonempty (F.obj (L x) ≅ T.obj (L x))) :
    MonoidallyIsomorphic F T := by
  apply exists_monoidalIso_of_braided_simpleIso k
  intro i
  obtain ⟨x,⟨e⟩⟩ := @GradedVec.line_iso_simple k _ G i.rep i.simple_rep
  exact ⟨F.mapIso e.symm ≪≫ (t x).some ≪≫ T.mapIso e⟩

theorem stabilizer_iff (F : LinearBraidedEquivalence k (Z) (Z)) :
    BraidedAutEquivClass.of F ∈ BraidedAutEquivClass.trivialOn k (I) ↔
      ∀ x, (doubleOrthogonalEquiv a (BraidedAutEquivClass.of F)).val (x,1) = (x,1) := by
  rw [BraidedAutEquivClass.mem_trivialOn]
  have t := (doubleMarking a).autEquiv_iso F
  constructor
  · rintro ⟨i,_⟩ x
    exact (doubleMarking a).unique ((t (x,1)).some.symm ≪≫
      F.equiv.functor.mapIso (positive_pair a x).some.symm ≪≫ i.app (L x) ≪≫ (positive_pair a x).some)
  · intro h
    let : (I).Additive := ⟨by intros; exact Center.ext _ _ rfl⟩
    let : (I).Linear k := ⟨by intros; exact Center.ext _ _ rfl⟩
    apply monoidal_of_lines a
    intro x
    have e := t (x,1)
    rw [show ((doubleMarking a).autEquiv (BraidedAutEquivClass.of F)).val (x,1) = (x,1) from h x] at e
    exact ⟨F.equiv.functor.mapIso (positive_pair a x).some ≪≫ e.some ≪≫
      (positive_pair a x).some.symm⟩

theorem fixed_iff (g : BraidedAutEquivClass k (Z)) :
    g ∈ BraidedAutEquivClass.trivialOn k (I) ↔
      (doubleOrthogonalEquiv a g).val ∈ PointedPicard.fixed (Q) := by
  induction g using Quotient.inductionOn with
  | _ F =>
    rw [show Quotient.mk _ F = BraidedAutEquivClass.of F from rfl,stabilizer_iff]
    exact ⟨fun t => ⟨(doubleOrthogonalEquiv a _).property,t⟩,fun t => t.2⟩

/-- Proposition 5.12 with actual classes of braided autoequivalences. -/
def stabilizerEquiv :
    BraidedAutEquivClass.trivialOn k (I) ≃* PointedPicard.fixed (Q) := by
  let f (g : BraidedAutEquivClass.trivialOn k (I)) : PointedPicard.fixed (Q) :=
    ⟨(doubleOrthogonalEquiv a g.val).val,(fixed_iff a _).mp g.property⟩
  have b : Function.Bijective f := by
    constructor
    · intro g h e
      have w := congrArg Subtype.val e
      exact Subtype.ext ((doubleOrthogonalEquiv a).injective (Subtype.ext w))
    · intro p
      obtain ⟨g,h⟩ := (doubleOrthogonalEquiv a).surjective ⟨p.val,p.property.1⟩
      have eq : (doubleOrthogonalEquiv a g).val = p.val := congrArg Subtype.val h
      exact ⟨⟨g,(fixed_iff a _).mpr (eq.symm ▸ p.property)⟩,Subtype.ext eq⟩
  refine MulEquiv.mk' (Equiv.ofBijective f b) fun g h => ?_
  have w := congrArg Subtype.val (map_mul (doubleOrthogonalEquiv a) g.val h.val)
  exact Subtype.ext w

end CatLib.AbelianThreeCocycle
