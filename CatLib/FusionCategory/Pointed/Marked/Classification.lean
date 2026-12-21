/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:12:35 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Marked.Presentation
public import CatLib.Models.GradedVec.Twist.LagrangianRealization

/-! # Pointed modular extensions with their original symmetric markings -/
@[expose] public section
noncomputable section
namespace CatLib.PointedBraidedFusion
open CategoryTheory MonoidalCategory PointedBraiding AbelianThreeCocycle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {k : Type u} [Field k] {C D E : PointedBraidedFusion k}
attribute [local instance] asBraided
attribute [local instance] Abelian.hasFiniteBiproducts
variable [IsAlgClosed k]
variable [CharZero k] {B : Type u} [CommGroup B] [Finite B]
namespace Base
variable {S : Base k B} {X Y : S.Extension} {T W : LagrangianExtension k B}

theorem Presents.compare (p : Presents X T) (r : Presents Y W) :
    X.equivalent Y ↔ T.Equivalent W := by
  obtain ⟨i,h,a⟩ := p
  obtain ⟨j,g,b⟩ := r
  rw [Extension.equivalent_iff,LagrangianExtension.equivalent_iff_marks]
  constructor
  · rintro ⟨f,d,c⟩
    refine ⟨(i.trans f).trans j.symm,fun x => ?_,fun χ => ?_⟩
    · rw [← g,MulEquiv.trans_apply,MulEquiv.trans_apply,j.apply_symm_apply,d,h]
    · rw [MulEquiv.trans_apply,MulEquiv.trans_apply,a,c,← b,j.symm_apply_apply]
  · rintro ⟨f,d,c⟩
    refine ⟨(i.symm.trans f).trans j,fun x => ?_,fun χ => ?_⟩
    · rw [MulEquiv.trans_apply,MulEquiv.trans_apply,g,d,← h,i.apply_symm_apply]
    · rw [MulEquiv.trans_apply,MulEquiv.trans_apply,← a,i.symm_apply_apply,c,b]

def related (S : Base k B) : Setoid S.Extension where
  r := Extension.equivalent
  iseqv := ⟨fun X => LinearBraidedEmbedding.Over.refl X.i,
    fun {_ _} h => LinearBraidedEmbedding.Over.symm h,
    fun {_ _ _} h g => LinearBraidedEmbedding.Over.trans h g⟩

abbrev Components (S : Base k B) := Quotient S.related

def component (X : S.Extension) : S.Components := Quotient.mk _ X

def read (S : Base k B) : S.Components → LagrangianExtension.Classes k B :=
  Quotient.lift (fun X => X.presentation.choose.classOf) (fun X Y h =>
    Quotient.sound ((X.presentation.choose_spec.compare Y.presentation.choose_spec).mp h))

theorem Presents.read_component (p : Presents X T) : S.read (component X) = T.classOf :=
  Quotient.sound ((X.presentation.choose_spec.compare p).mp
    (LinearBraidedEmbedding.Over.refl X.i))

def metricEquiv (S : Base k B) : S.Components ≃ LagrangianExtension.Classes k B :=
  Equiv.ofBijective S.read (by
    constructor
    · intro x y
      induction x,y using Quotient.inductionOn₂ with | _ X Y =>
      exact fun e => Quotient.sound ((X.presentation.choose_spec.compare
        Y.presentation.choose_spec).mpr (Quotient.exact e))
    · intro x
      induction x using Quotient.inductionOn with | _ T =>
      obtain ⟨X,h⟩ := S.realize T
      exact ⟨component X,h.read_component⟩)

/-- This law is contraction of the anti-diagonal on metric presentations. -/
instance (S : Base k B) : CommGroup S.Components := S.metricEquiv.commGroup

def metricIso (S : Base k B) : S.Components ≃* LagrangianExtension.Classes k B :=
  S.metricEquiv.mulEquiv

def softIso (S : Base k B) : S.Components ≃* ScalarH3.soft B kˣ :=
  S.metricIso.trans (LagrangianExtension.softEquiv k B)

def toCohomology (S : Base k B) : S.Components →* ScalarH3 B kˣ :=
  (LagrangianExtension.toH3 k B).comp S.metricIso.toMonoidHom

theorem exact_sequence (S : Base k B) :
    Function.Injective S.toCohomology ∧
    S.toCohomology.range = (ScalarH3.alternation B kˣ).ker ∧
    Function.Surjective (ScalarH3.alternation B kˣ) := by
  obtain ⟨i,h,s⟩ := LagrangianExtension.exact_sequence (k := k) (B := B)
  refine ⟨i.comp S.metricIso.injective,?_,s⟩
  rw [← h]
  apply SetLike.ext
  intro a
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨S.metricIso x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨S.metricIso.symm x,congrArg (LagrangianExtension.toH3 k B)
      (S.metricIso.apply_symm_apply x)⟩

end Base
end CatLib.PointedBraidedFusion
