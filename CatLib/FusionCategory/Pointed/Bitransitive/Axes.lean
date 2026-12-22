/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 09:57:56 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Bitransitive.Commuting
public import CatLib.FusionCategory.Pointed.ReverseVertices
public import CatLib.Models.GradedVec.Twist.Pushforward
public import CatLib.CategoryTheory.Monoidal.ReverseFunctor

/-! # The two coordinate functors of a graded bimodule -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory MonoidalOpposite GradedVec SubgroupDatum
open scoped Classical
universe u
variable {k G H Γ : Type u} [Field k] [Group G] [Group H] [Group Γ]
attribute [local instance] FusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 4096
local notation "T" => Untwisted k Γ
local notation "V" => Untwisted k G
local notation "W" => (Untwisted k Γ)ᴹᵒᵖ
local notation "L" => homogeneousLine _ (trivialTwist k G)
local notation "D" => homogeneousLine _ (trivialTwist k Γ)

variable (k) (l : G →* Γ) (r : H →* Γ)

/-- The right coordinate is read with the opposite tensor order. -/
structure Axes where
  left : (V)ᴹᵒᵖ ⥤ W
  right : Untwisted k H ⥤ W
  [leftMon : left.Monoidal]
  [rightMon : right.Monoidal]
  [leftAdd : left.Additive]
  [rightAdd : right.Additive]
  [leftLin : left.Linear k]
  [rightLin : right.Linear k]
  leftLine (g : G) : (left.obj (mop (L g))).unmop ≅ D (l g)
  rightLine (g : H) : (right.obj (homogeneousLine _ (trivialTwist k H) g)).unmop ≅ D (r g⁻¹)
  compatible (X : (V)ᴹᵒᵖ) (Y : Untwisted k H) :
    Interchange.Compatible (left.obj X).unmop.obj (right.obj Y).unmop.obj

attribute [instance] Axes.leftMon Axes.rightMon Axes.leftAdd Axes.rightAdd Axes.leftLin Axes.rightLin

theorem inverseDegrees [Finite G] [IsAlgClosed k] :
    ∃ E : V ≌ (V)ᴹᵒᵖ, E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
      ∀ g, Nonempty (E.functor.obj (L g) ≅ mop (L g⁻¹)) := by
  let h := trivialTwist k G
  let e := SimpleClass.equivOfEquivalence (unmopEquiv V)
  let j := (Equiv.inv G).trans (degreeClasses h)
  let (x : G) : Simple (L x) := GradedVec.simple_line k x
  have reps (a : G) : (e.symm (j a)).rep ≅ inverseLine h a :=
    (unmopEquiv V).inverse.mapIso ((SimpleClass.mapRepIso (unmopEquiv V).functor (e.symm (j a))).symm ≪≫
      eqToIso (congrArg SimpleClass.rep (e.apply_symm_apply (j a))) ≪≫ SimpleClass.repOfIso (L a⁻¹))
  let i : inverseLine h 1 ≅ 𝟙_ (V)ᴹᵒᵖ :=
    (unmopEquiv V).inverse.mapIso (eqToIso (congrArg (L) inv_one) ≪≫ lineUnitIso _ h)
  apply PointedFusionCategory.reconstructWithVertices (inverseLine h) (inverseVertex h) _ h
    (j.trans e.symm) reps i
  intro a b c
  simpa only [inv_one] using inverseVertex_assoc h a b c

theorem push_support (X : V) (a : Γ)
    (x : ((Pushforward.diagram l).obj X.obj).obj ⟨a⟩) (nz : x ≠ 0) : a ∈ l.range := by
  by_contra h
  apply nz
  clear nz
  induction x using Pushforward.induction l X.obj a with
  | zero => rfl
  | add x y i j => rw [i,j,add_zero]
  | single b p _ => exact (h ⟨b,p⟩).elim

abbrev axis (f : G →* Γ) : (V)ᴹᵒᵖ ⥤ W :=
  reversedFunctor (Pushforward.twisted f _ (trivialTwist k Γ))

instance axisAdditive (f : G →* Γ) : (axis k f).Additive where
  map_add := by
    intro X Y a b
    apply Quiver.Hom.unmop_inj
    exact (Pushforward.twisted f _ (trivialTwist k Γ)).map_add (f := a.unmop) (g := b.unmop)

instance axisLinear (f : G →* Γ) : (axis k f).Linear k where
  map_smul {_ _} g a := by
    apply Quiver.Hom.unmop_inj
    exact (Pushforward.twisted f _ (trivialTwist k Γ)).map_smul a g.unmop

theorem axes_exist [IsAlgClosed k] [Finite G] [Finite H] [Finite Γ]
    (comm : ∀ x y, l x * r y = r y * l x) : Nonempty (Axes k l r) := by
  obtain ⟨E,lin,⟨mon⟩,lines⟩ := inverseDegrees (G := H) k
  let := E.functor.additive_of_preserves_binary_products
  refine ⟨{
    left := axis k l
    right := E.functor ⋙ axis k r
    leftLine := fun g => (Pushforward.lineIso (k := k) l g).symm
    rightLine := fun g => ((axis k r).mapIso (lines g).some).unmop ≪≫
      (Pushforward.lineIso (k := k) r g⁻¹).symm
    compatible := ?_ }⟩
  intro X Y a b x y nx ny
  obtain ⟨i,hi⟩ := push_support k l X.unmop a x nx
  obtain ⟨j,hj⟩ := push_support k r (E.functor.obj Y).unmop b y ny
  rw [← hi,← hj,comm]

variable {k l r}
def Axes.cross (A : Axes k l r) : CommutingTranslations A.left A.right :=
  Interchange.commuting _ _ A.compatible

end CatLib.TwistedGradedVec
