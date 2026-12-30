/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:10:56 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionLink
public import CatLib.TensorCategory.TensorPower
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

/-- Levels use the standard power with the new factor on the left. -/
abbrev level (X : C) := tensorPowerObject X

/-- A factor may be adjoined at either end of a tensor power. -/
abbrev level_snoc (X : C) (n : ℕ) : level X n ⊗ X ≅ level X (n + 1) :=
  tensorPowerShift X n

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

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C M N : Type*} [Category* C] [FusionCategory k C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C M k] [LinearModuleCategory C N k]
    {E : M ⥤ N} [E.Additive] [E.Linear k] {X Y : C}
    {P : ActionLink E X} {Q : ActionLink E Y} {f g : X ⟶ Y}

omit [IsAlgClosed k] [E.Linear k] in
theorem lift_zero (P : ActionLink E X) (Q : ActionLink E Y) : P.Lifts Q 0 := by
  intro m
  let : (actionRight C (E.obj m)).Additive := Functor.additive_of_preserves_binary_products _
  let : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  change (actionRight C (E.obj m)).map (0 : X ⟶ Y) ≫ _ =
    _ ≫ E.map ((actionRight C m).map (0 : X ⟶ Y))
  rw [Functor.map_zero,Functor.map_zero,E.map_zero,Limits.zero_comp,Limits.comp_zero]

omit [IsAlgClosed k] [E.Linear k] in
theorem Lifts.add (a : P.Lifts Q f) (b : P.Lifts Q g) : P.Lifts Q (f + g) := by
  intro m
  let : (actionRight C (E.obj m)).Additive := Functor.additive_of_preserves_binary_products _
  let : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  change (actionRight C (E.obj m)).map (f + g) ≫ _ =
    _ ≫ E.map ((actionRight C m).map (f + g))
  rw [Functor.map_add,Functor.map_add,Preadditive.add_comp,E.map_add,Preadditive.comp_add]
  exact congrArg₂ (· + ·) (a m) (b m)

omit [IsAlgClosed k] [E.Additive] in
theorem Lifts.smul (a : P.Lifts Q f) (c : k) : P.Lifts Q (c • f) := by
  intro m
  change (actionRight C (E.obj m)).map (c • f) ≫ _ =
    _ ≫ E.map ((actionRight C m).map (c • f))
  rw [Functor.map_smul,Functor.map_smul,Linear.smul_comp,E.map_smul,Linear.comp_smul]
  exact congrArg (c • ·) (a m)

omit [E.Additive] in
theorem simple_full (P : ActionLink E X) [Simple X] : P.FullPair P := by
  intro f
  obtain ⟨c,rfl⟩ := endomorphism_simple_eq_smul_id k f
  exact P.lift_id.smul c

variable [Simple X] [ExactPairing X X] (d : P.Dual)
    (step : ∀ n, Semisimple.OneNew k (level X (n+2)) (level X n))
include d step

theorem Dual.full (n : ℕ) : (P.power n).FullPair (P.power n) := by
  refine diagonal_of_slide (fun i j => (P.power i).FullPair (P.power j))
    (fun i j => d.slide (P.power i) (P.power j)) ?_ ?_ ?_ n
  · let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
    exact simple_full (unit E)
  · let : Simple (level X 1) := Simple.of_iso (ρ_ X)
    exact simple_full _
  · intro i a b f
    exact (step i).induction (IsMultifusionCategory.semisimple (k := k) _)
      (IsMultifusionCategory.semisimple (k := k) _) ((P.power (i+2)).Lifts (P.power (i+2)))
      (lift_zero _ _) (fun _ _ p q => p.add q) (fun c => (P.power (i+2)).lift_id.smul c)
      (fun u v => (a u).comp (b v)) f

theorem Dual.full_pair (apart : ∀ n, ∀ f : level X n ⟶ level X (n+1), f = 0) (n m : ℕ) :
    (P.power n).FullPair (P.power m) := by
  apply all_of_slide (fun i j => (P.power i).FullPair (P.power j))
    (fun i j => d.slide (P.power i) (P.power j)) (d.full step) _ n m
  intro i f
  rw [apart i f]
  exact lift_zero _ _

end CatLib.ActionLink
