/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:23:33 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.Pushforward
public import CatLib.Models.GradedVec.Twist.BraidedDegrees

/-! # Lifting all isometries to braided tensor functors

First change the tensorator by an abelian cochain. The remaining functor
is pushforward along the degree map for a pulled-back abelian cocycle.
Its underlying pushforward sums each fibre, so the degree homomorphism
may have a nontrivial kernel.
-/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open CategoryTheory MonoidalCategory GradedVec GradedVec.Pushforward
universe u
variable {k G H : Type u} [Field k] [CommGroup G] [CommGroup H] (f : G →* H)
local notation "D" I => Discrete I ⥤ ModuleCat k
set_option quotPrecheck false in
local notation "P" => (diagram (k := k) f).obj
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear

theorem pushforward_crossing (c : H → H → kˣ) (X Y : D G) :
    Pushforward.tensorHom f X Y ≫ (diagram f).map (crossing (fun a b => c (f a) (f b)) X Y) =
      crossing c (P X) (P Y) ≫ Pushforward.tensorHom f Y X := by
  apply Pushforward.tensor_ext f X Y
  intro a b x y
  dsimp only
  simp only [NatTrans.comp_app, ModuleCat.comp_apply, Pushforward.tensorHom_pure, map_inj,
    crossing_pure, map_smul]
  congr 1
  apply inj_pure_congr

/-- Pushforward with its source written as the pullback abelian cocycle. -/
abbrev cocyclePushforward (w : cocycles H kˣ) : Vec (pull f w) ⥤ Vec w :=
  Pushforward.twisted f w.val.1 (Laws.pentagon w.property)

instance (w : cocycles H kˣ) : (cocyclePushforward f w).Monoidal :=
  inferInstanceAs (Pushforward.twisted f w.val.1 (Laws.pentagon w.property)).Monoidal

instance (w : cocycles H kˣ) : (cocyclePushforward f w).Additive :=
  inferInstanceAs (Pushforward.twisted f w.val.1 (Laws.pentagon w.property)).Additive

instance (w : cocycles H kˣ) : (cocyclePushforward f w).Linear k :=
  inferInstanceAs ((Pushforward.twisted f w.val.1 (Laws.pentagon w.property)).Linear k)

/-- The pushforward preserves both tensor products and braidings for a pullback cocycle. -/
@[instance_reducible] def pushforwardBraided (w : cocycles H kˣ) :
    letI := twistedBraiding w.property
    letI := twistedBraiding (pull f w).property
    (cocyclePushforward f w).Braided := by
  letI := twistedBraiding w.property
  letI := twistedBraiding (pull f w).property
  let m : (cocyclePushforward f w).Monoidal := inferInstance
  exact { m with braided := fun X Y => ObjectProperty.hom_ext _ (pushforward_crossing f w.val.2 X.obj Y.obj) }

/-- The fullness assertion of EGNO 8.4.12 for actual braided graded vector
spaces. Every quadratic-form-preserving homomorphism, bijective or otherwise,
is realized by a linear braided tensor functor on the specified lines. -/
theorem exists_functor_of_isometry (v : cocycles G kˣ) (w : cocycles H kˣ)
    (t : ∀ a, v.val.2 a a = w.val.2 (f a) (f a)) :
    letI := twistedBraiding v.property
    letI := twistedBraiding w.property
    ∃ (F : Vec v ⥤ Vec w) (_ : F.Additive) (_ : F.Linear k) (_ : F.Braided),
      ∀ a : G, Nonempty (F.obj (line k a) ≅ line k (f a)) := by
  let z := pull f w
  obtain ⟨j,e⟩ := (exists_gauge_iff v z).mpr t
  let := twistedBraiding v.property
  let := twistedBraiding w.property
  let := twistedBraiding z.property
  let E := gaugeEquivalence v z j e
  let K : Vec z ⥤ Vec w := cocyclePushforward f w
  let : K.Additive := inferInstanceAs (cocyclePushforward f w).Additive
  let : K.Linear k := inferInstanceAs ((cocyclePushforward f w).Linear k)
  let : K.Braided := pushforwardBraided f w
  refine ⟨E.equiv.functor ⋙ K, inferInstance, inferInstance, inferInstance, fun a => ?_⟩
  exact ⟨(Pushforward.lineIso (k := k) f a).symm⟩

/-- The pullback test also detects existence of a braided functor for
an arbitrary group map. No injectivity or surjectivity is assumed. -/
theorem exists_functor_iff_pullClass (v : cocycles G kˣ) (w : cocycles H kˣ) :
    letI := twistedBraiding v.property
    letI := twistedBraiding w.property
    (∃ (F : Vec v ⥤ Vec w) (_ : F.Additive) (_ : F.Linear k) (_ : F.Braided),
      ∀ a : G, Nonempty (F.obj (line k a) ≅ line k (f a))) ↔
        (QuotientGroup.mk v : Cohomology G kˣ) = pullClass f (QuotientGroup.mk w) := by
  let := twistedBraiding v.property
  let := twistedBraiding w.property
  rw [class_eq_pullClass_iff]
  constructor
  · rintro ⟨F,ha,hl,hb,h⟩ a
    exact diagonal_of_line_iso v w F a (f a) (h a).some
  · exact exists_functor_of_isometry f v w

end CatLib.AbelianThreeCocycle
