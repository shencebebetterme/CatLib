/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:19:35 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Splitting
public import CatLib.Classification.RankFour.TwoDTwo.Blocks
public import CatLib.FusionCategory.Center.RightVacuum

/-! # Actual recoupling matrices for a two-generator splitting -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory Category MonoidalCategory TensorRightComparison Transition
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A Y : C}


namespace Splitting

variable (S : Splitting A Y)
local notation "V" => atom Y
local notation "N" => presentation A Y

/-- Simplicity and separation of the four objects in the original category. -/
structure Distinct (A Y : C) : Prop where
  simple : ∀ i, Simple (carrier A Y i)
  separate : ∀ i j, (carrier A Y i ≅ carrier A Y j) → i = j

namespace Distinct
variable (d : Distinct A Y)
include d

theorem scalar (i j : State) (f : carrier A Y i ⟶ carrier A Y j) :
    Frame.Scalar ℂ (carrier A Y) f := by
  let := d.simple i
  unfold Frame.Scalar
  split
  · rename_i e
    subst j
    obtain ⟨z,hz⟩ := endomorphism_simple_eq_smul_id ℂ f
    exact ⟨z,hz.symm⟩
  rename_i n
  let := d.simple j
  by_contra q
  have := (isIso_iff_nonzero f).mpr q
  exact n (d.separate i j (asIso f))

theorem nonzero (i : State) : 𝟙 (word (tensorRight A) (tensorRight Y) i) ≠ 0 := by
  let := d.simple i
  exact identity_ne_zero (N i) (id_nonzero _)

theorem matrices (h : S.diagram.Balanced) : ∃ M : Matrices, S.diagram.Realizes M := by
  have a := S.a_translated
  have y := S.y_translated
  have p := S.diagram.aComplete
  have q := S.diagram.yComplete
  obtain ⟨u,hu,ru⟩ := empty_translated.entries (a.mul a)
    (Frame.Complete.mul _ _ p p) d.scalar S.line_hom
  obtain ⟨v,hv,rv⟩ := (a.mul y).entries (y.mul a)
    (Frame.Complete.mul _ _ q p) d.scalar S.pass_hom
  choose m hm rm using (fun s => (S.out_translated s).entries (y.mul y)
    (Frame.Complete.mul _ _ q q) d.scalar (S.col_inc s))
  exact ⟨⟨u,v,m⟩,d.nonzero,h,⟨hu,hv,hm⟩,ru,rv,rm⟩

end Distinct

theorem vacuum {M : Matrices} (R : S.diagram.Realizes M) :
    tensorRight Y ◁ₜ (S.diagram.col none).i ≫ (S.diagram.col none).r ▷ₜ tensorRight Y =
      M.C • 𝟙 (tensorRight Y) := by
  have h := (R.square none).read generator none (none,none) rfl
  have e : (S.diagram.normal (out none)).inclusion generator generator none =
      𝟙 (tensorRight Y) := Frame.inclusion_self _ _ _
  have d : S.diagram.yy.ret generator (none,none) =
      (S.diagram.col none).r ▷ₜ tensorRight Y := by
    change (S.diagram.col none).r ▷ₜ tensorRight Y ≫ 𝟙 _ = _
    exact comp_id _
  change (S.diagram.normal (out none)).inclusion generator generator none ≫ _ ≫
    S.diagram.yy.ret generator (none,none) = _ at h
  rw [e,d] at h
  exact (id_comp _).symm.trans h

theorem squared_vacuum [Simple Y] {M : Matrices} (R : S.diagram.Realizes M)
    (q : ExactPairing Y Y) (p : PivotalStructure C) :
    (M.C * FusionCenter.pivotalDimension ℂ p Y)^2 = 1 :=
  square_loop (S.col none) q (S.vacuum R) p

end Splitting
end CatLib.RankFour.TwoDTwo
