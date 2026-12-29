/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:10:56 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionLink
public import CatLib.FusionCategory.FusionChannels.TowerFullness
public import CatLib.FusionCategory.Frobenius.ModuleDynkin

/-! # Naturality on powers of a self-dual generator

For a tower with at most one new summand at each step, every
endomorphism is detected by scalars and the preceding step of the same
parity. Duality moves a tensor factor across a naturality square.
-/

@[expose] public section
noncomputable section
namespace CatLib.ActionLink
open CategoryTheory MonoidalCategory MonoidalLeftAction Category TensorLink
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section
variable {C M N : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Category* N] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    {E : M ⥤ N} {X : C}

/-- The left-associated action is iterated by adjoining a factor on the left. -/
def level (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | n+1 => X ⊗ level X n

/-- A factor may be adjoined at either end of a tensor power. -/
def level_snoc (X : C) : ∀ n, level X n ⊗ X ≅ level X (n + 1)
  | 0 => (λ_ X) ≪≫ (ρ_ X).symm
  | n+1 => (α_ X (level X n) X) ≪≫ whiskerLeftIso X (level_snoc X n)

/-- Compare right translations and left actions in every monoidal category. -/
def towerLevel (X : C) : ∀ n, tower X n ≅ level X n
  | 0 => Iso.refl _
  | n+1 => whiskerRightIso (towerLevel X n) X ≪≫ level_snoc X n

def power (P : ActionLink E X) : ∀ n, ActionLink E (level X n)
  | 0 => unit E
  | n+1 => P.mul (power P n)

theorem concat (P : ActionLink E X) (n m : ℕ) :
    ∃ a : level X n ⊗ level X m ≅ level X (m+n),
      ((P.power n).mul (P.power m)).Lifts (P.power (m+n)) a.hom := by
  induction n with
  | zero => exact ⟨λ_ _,left_unit _⟩
  | succ n ih =>
    obtain ⟨a,h⟩ := ih
    exact ⟨α_ _ _ _ ≪≫ whiskerLeftIso X a,
      (reassoc_link P (P.power n) (P.power m)).comp (h.left P)⟩

end

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C M N : Type*} [Category.{0} C] [FusionCategory k C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C M k] [LinearModuleCategory C N k]
    {E : M ⥤ N} [E.Additive] [E.Linear k] {X Y : C}
    {P : ActionLink E X} {Q : ActionLink E Y} {f g : X ⟶ Y}

omit [IsAlgClosed k] [CharZero k] [E.Linear k] in
theorem lift_zero (P : ActionLink E X) (Q : ActionLink E Y) : P.Lifts Q 0 := by
  intro m
  let : (actionRight C (E.obj m)).Additive := Functor.additive_of_preserves_binary_products _
  let : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  change (actionRight C (E.obj m)).map (0 : X ⟶ Y) ≫ _ =
    _ ≫ E.map ((actionRight C m).map (0 : X ⟶ Y))
  rw [Functor.map_zero,Functor.map_zero,E.map_zero,Limits.zero_comp,Limits.comp_zero]

omit [IsAlgClosed k] [CharZero k] [E.Linear k] in
theorem Lifts.add (a : P.Lifts Q f) (b : P.Lifts Q g) : P.Lifts Q (f + g) := by
  intro m
  let : (actionRight C (E.obj m)).Additive := Functor.additive_of_preserves_binary_products _
  let : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  change (actionRight C (E.obj m)).map (f + g) ≫ _ =
    _ ≫ E.map ((actionRight C m).map (f + g))
  rw [Functor.map_add,Functor.map_add,Preadditive.add_comp,E.map_add,Preadditive.comp_add]
  exact congrArg₂ (· + ·) (a m) (b m)

omit [IsAlgClosed k] [E.Additive] [CharZero k] in
theorem Lifts.smul (a : P.Lifts Q f) (c : k) : P.Lifts Q (c • f) := by
  intro m
  change (actionRight C (E.obj m)).map (c • f) ≫ _ =
    _ ≫ E.map ((actionRight C m).map (c • f))
  rw [Functor.map_smul,Functor.map_smul,Linear.smul_comp,E.map_smul,Linear.comp_smul]
  exact congrArg (c • ·) (a m)

omit [E.Additive] [CharZero k] in
theorem simple_full (P : ActionLink E X) [Simple X] : P.FullPair P := by
  intro f
  obtain ⟨c,rfl⟩ := endomorphism_simple_eq_smul_id k f
  exact P.lift_id.smul c

variable [Simple X] [ExactPairing X X] (d : P.Dual)
    (step : ∀ n, OneNew k (level X (n+2)) (level X n))
include d step

theorem Dual.full (n : ℕ) : (P.power n).FullPair (P.power n) := by
  induction n with
  | zero =>
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
    exact simple_full (unit E)
  | succ n ih =>
    cases n with
    | zero =>
      let : Simple (level X 1) := Simple.of_iso (ρ_ X)
      exact simple_full _
    | succ n =>
      have a := (d.slide (P.power (n+1)) (P.power n)).mpr ih
      have b := (d.slide (P.power n) (P.power (n+1))).mp ih
      exact fun f => (step n).induction ((P.power (n+2)).Lifts (P.power (n+2)))
        (lift_zero _ _) (fun _ _ p q => p.add q)
        (fun c => (P.power (n+2)).lift_id.smul c) (fun u v => (a u).comp (b v)) f

theorem Dual.full_pair (apart : ∀ n, ∀ f : level X n ⟶ level X (n+1), f = 0) (n m : ℕ) :
    (P.power n).FullPair (P.power m) := by
  by_cases a : n=m
  · subst m
    exact d.full step n
  by_cases b : n+1=m
  · subst m
    exact fun f => (apart _ f).symm ▸ lift_zero _ _
  by_cases c : m+1=n
  · subst n
    apply (d.slide (P.power m) (P.power m)).mpr
    exact fun f => (apart _ f).symm ▸ lift_zero _ _
  by_cases less : n<m
  · cases m with
    | zero => omega
    | succ m =>
      apply (d.slide (P.power n) (P.power m)).mp
      exact full_pair apart (n+1) m
  · cases n with
    | zero => omega
    | succ n =>
      apply (d.slide (P.power n) (P.power m)).mpr
      exact full_pair apart n (m+1)
termination_by n-m+(m-n)
decreasing_by all_goals omega

end CatLib.ActionLink
