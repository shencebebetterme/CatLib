/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:22:58 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.MultilinearEvaluation

/-!
# Representation of multivariable cochains

Evaluating one end factor at each argument gives a bijection between
`Hom(P, R ⊗ U(Tⁿ B))` and natural families in `n` variables. The induction
uses naturality in the first variable to reconstruct the outermost factor.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Multilinear
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    (B : RelativeCenter F) {n : ℕ} {P R P' R' : D}

local notation "T" => Cobar.term (step k F) B

section Representation
attribute [local instance] hasRightDualTensor

variable [Preadditive D] [Linear k D] [F.Additive] [F.Linear k]
    [∀ X Y : D, Module.Finite k (X ⟶ Y)] [HasRightDual B]

@[instance_reducible] private def rightTerm (n : ℕ) : HasRightDual (T n).1 := by
  let := termRightDual k F B n
  exact { rightDual := ((T n)ᘁ).1, exact := mapExactPairing (RelativeCenter.forget F) (T n) ((T n)ᘁ) }

@[instance_reducible] private def rightImage (X : C) : HasRightDual (F.obj X) :=
  { rightDual := F.obj (Xᘁ), exact := mapExactPairing F X (Xᘁ) }

theorem expand_injective [HasRightDual R] :
    Function.Injective (expand k F B (n := n) (P := P) (R := R)) := by
  induction n generalizing P R with
  | zero => exact fun _ _ h => congrFun h PUnit.unit
  | succ n ih =>
    let := rightTerm k F B n
    let hd (X : C) : HasRightDual (F.obj X) := rightImage k F X
    intro g h e
    apply peel_ext k F (Q := T n)
    intro X
    apply ih (P := P ⊗ F.obj X) (R := R ⊗ F.obj X)
    exact funext fun w => congrFun e (X, w)

theorem expand_natural [HasRightDual R] (g : P ⟶ R ⊗ (T n).1) :
    Natural (expand k F B g) := by
  induction n generalizing P R with
  | zero => trivial
  | succ n ih =>
    let := rightTerm k F B n
    let hd (X : C) : HasRightDual (F.obj X) := rightImage k F X
    refine ⟨fun X => ih (oneStep k F B g X), fun {X Y} f => ?_⟩
    have h : P ◁ F.map f ≫ oneStep k F B g Y =
        oneStep k F B g X ≫ (R ◁ F.map f) ▷ (T n).1 := by
      simp only [oneStep, ← peelEquiv_app]
      exact (peelEquiv k F P R (T n) g).naturality f
    change change _ _ (expand k F B (oneStep k F B g Y)) =
      change _ _ (expand k F B (oneStep k F B g X))
    rw [← expand_change, ← expand_change, id_whiskerRight, Category.comp_id, Category.id_comp, h]

theorem exists_expand [HasRightDual R] {t : Family F n P R B.1} (ht : Natural t) :
    ∃ g : P ⟶ R ⊗ (T n).1, expand k F B g = t := by
  induction n generalizing P R with
  | zero => exact ⟨t PUnit.unit, funext fun w => by cases w; rfl⟩
  | succ n ih =>
    let := rightTerm k F B n
    let hd (X : C) : HasRightDual (F.obj X) := rightImage k F X
    choose g hg using fun X => ih (ht.1 X)
    let a : F ⋙ tensorLeft P ⟶ F ⋙ tensorLeft R ⋙ tensorRight (T n).1 :=
      { app := g
        naturality := by
          intro X Y f
          change P ◁ F.map f ≫ g Y = g X ≫ (R ◁ F.map f) ▷ (T n).1
          apply expand_injective k F B (n := n) (R := R ⊗ F.obj Y)
          have e := ht.2 f
          rw [← hg, ← hg, ← expand_change, ← expand_change, id_whiskerRight,
            Category.comp_id, Category.id_comp] at e
          exact e }
    obtain ⟨f, hf⟩ := (peelEquiv k F P R (T n)).surjective a
    refine ⟨f, funext fun w => ?_⟩
    have e : oneStep k F B f w.1 = g w.1 :=
      (peelEquiv_app k F (Q := T n) f w.1).symm.trans (NatTrans.congr_app hf w.1)
    exact congrFun ((congrArg (expand k F B (n := n)) e).trans (hg w.1)) w.2

variable [MonoidalPreadditive D] [MonoidalLinear k D]

/-- Iterated evaluation identifies maps into a cobar term with all natural
cochains, in every degree. Only the output coefficients need right duals. -/
def expandEquiv (n : ℕ) (P R : D) [HasRightDual R] :
    (P ⟶ R ⊗ (T n).1) ≃ₗ[k] cochains F n P R B.1 k :=
  LinearEquiv.ofBijective
    ((expandLinear k F B n P R).codRestrict _ (expand_natural k F B))
    ⟨fun _ _ h => expand_injective k F B (congrArg Subtype.val h), fun t => by
      obtain ⟨g, hg⟩ := exists_expand k F B (t := t.val) t.property
      exact ⟨g, Subtype.ext hg⟩⟩

end Representation

end CatLib.DavydovYetter.Multilinear
