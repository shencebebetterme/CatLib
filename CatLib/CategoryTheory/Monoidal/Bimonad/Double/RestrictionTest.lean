/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:24:17 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.RestrictedPair
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Across

/-! # Detecting the crossing identities by restriction to modules -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Centralizer
variable {T : Monad C}
local notation "F" => T.toFunctor
local notation "μ₀" => T.μ.app
local notation "η₀" => T.η.app
variable [IsBimonad T]
open Functor.OplaxMonoidal IsBimonad
variable {X Y Z U V W : C}
open Bimonad
set_option maxHeartbeats 650000

theorem unit_of_restrict (p : Pass T X X)
    (h : (restrict p).app (𝟙_ T.Algebra) = (ρ_ X).hom ≫ (λ_ X).inv) : UnitLaw X p := by
  change p.app _ ≫ η (F) ▷ X = _ at h
  unfold UnitLaw
  rw [← assoc,h,assoc,Iso.inv_hom_id,comp_id]

omit [IsBimonad T] in
theorem vertical_input {A B D E : C} (a : A ⟶ D) (b : B ⟶ E)
    (f : X ⊗ D ⟶ D ⊗ X) (g : X ⊗ E ⟶ E ⊗ X) :
    X ◁ (a ⊗ₘ b) ≫ vertical f g = vertical (X ◁ a ≫ f) (X ◁ b ≫ g) := by
  simp only [vertical,tensorHom_def,whiskerLeft_comp,comp_whiskerRight,assoc]
  rw [associator_inv_naturality_right_assoc,associator_inv_naturality_middle_assoc,
    whisker_exchange_assoc,associator_naturality_right_assoc]

theorem tensor_of_restrict (p : Pass T X X)
    (h : ∀ M N : T.Algebra,
      (restrict p).app (M ⊗ N) = vertical ((restrict p).app M) ((restrict p).app N)) :
    TensorLaw X p := by
  apply (binary_iff (T := T) _).mp
  intro A B
  let M := T.free.obj A
  let N := T.free.obj B
  let i := (η₀) A ⊗ₘ (η₀) B
  have w : T.map i ≫ (M ⊗ N).a = δ (F) A B := by
    change T.map i ≫ δ (F) (T.obj A) (T.obj B) ≫ ((μ₀) A ⊗ₘ (μ₀) B) = _
    unfold i
    rw [← δ_natural_assoc,tensorHom_comp_tensorHom,T.right_unit,T.right_unit,
      tensorHom_id,id_whiskerRight,comp_id]
    rfl
  have t : X ◁ i ≫ (restrict p).app (M ⊗ N) = p.app (A ⊗ B) ≫ δ (F) A B ▷ X := by
    change _ ≫ p.app (T.obj A ⊗ T.obj B) ≫ (M ⊗ N).a ▷ X = _
    erw [← assoc,p.naturality i,assoc,← comp_whiskerRight,w]
    rfl
  rw [← t,h]
  exact (vertical_input (η₀ A) (η₀ B) _ _).trans
    (by erw [pre_free p,pre_free p])

variable [ExactPairing X Y]
    {p : Pass T X X} {q : Pass T Y Y}

def Matches (p : Pass T X X) (q : Pass T Y Y) : Prop :=
  ∀ M : T.Algebra, Across (A := M.A) (X := X) (Y := Y) ((restrict p).app M) ((restrict q).app M)

theorem Matches.right (h : Matches p q) (hu : UnitLaw X p) (ht : TensorLaw X p) :
    UnitLaw Y q ∧ TensorLaw Y q := by
  constructor
  · apply unit_of_restrict
    have w := h (𝟙_ T.Algebra)
    rw [restrict_unit p hu] at w
    exact w.right_unique (Across.one X Y)
  · apply tensor_of_restrict
    intro M N
    have w := h (M ⊗ N)
    rw [restrict_tensor p ht] at w
    exact w.right_unique ((h M).tensor (h N))

theorem Matches.left (h : Matches p q) (hu : UnitLaw Y q) (ht : TensorLaw Y q) :
    UnitLaw X p ∧ TensorLaw X p := by
  constructor
  · apply unit_of_restrict
    have w := h (𝟙_ T.Algebra)
    rw [restrict_unit q hu] at w
    exact w.left_unique (Across.one X Y)
  · apply tensor_of_restrict
    intro M N
    have w := h (M ⊗ N)
    rw [restrict_tensor q ht] at w
    exact w.left_unique ((h M).tensor (h N))

variable {M N : Object T.toFunctor} [ExactPairing M.X N.X]

@[instance_reducible]
def Matches.pairing (h : Matches (T := T) M.p N.p) : ExactPairing M N where
  evaluation' := ⟨ε_ M.X N.X,by
    apply pass_comm (T := T) (stack N.p M.p) (emptyPass T)
    intro A
    rw [restrict_empty,restrict_stack]
    exact (h (T.free.obj A)).cap.symm⟩
  coevaluation' := ⟨η_ M.X N.X,by
    apply pass_comm (T := T) (emptyPass T) (stack M.p N.p)
    intro A
    rw [restrict_empty,restrict_stack,assoc]
    exact (h (T.free.obj A)).cup⟩
  coevaluation_evaluation' := by
    apply Object.Hom.ext
    exact ExactPairing.coevaluation_evaluation M.X N.X
  evaluation_coevaluation' := by
    apply Object.Hom.ext
    exact ExactPairing.evaluation_coevaluation M.X N.X

end Centralizer
end CatLib.HopfDouble
