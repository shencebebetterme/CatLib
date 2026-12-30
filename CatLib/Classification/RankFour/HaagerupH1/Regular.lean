/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:16:10 +08:00
-/
module

public import CatLib.Classification.RankFour.HaagerupH1.LoopScalar
public import CatLib.Classification.RankFour.HaagerupH1.GaugeFix
public import CatLib.FusionCategory.Connection.RegularCaps
public import CatLib.FusionCategory.Connection.Recognition
public import CatLib.FusionCategory.Frobenius.LocalTracePair
public import CatLib.TensorCategory.Module.DualExactAction

/-! # Normalizing the left and right regular connections of a Haagerup realization -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.HaagerupH1
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open FusionTable TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "L" => Model.haagerupH1.table_laws
variable (P : Realization ℂ L)

open Connection
local notation "m" => fun x y => Model.haagerupH1.table x 1 y

def simpleLines : ChannelComparison.Labels (line P) := ⟨P.labels,fun _ => Iso.refl _⟩

theorem lineBasis : Basis ℂ (line P) :=
  Basis.of_generators ((simpleLines P).generators ℂ)

private theorem translation {X : P.C ⥤ P.C} [X.Additive] [X.Linear ℂ]
    (a : X ⊣ X) (scalar : ∀ Z, a.unit.app Z ≫ a.counit.app Z = loopScalar P • 𝟙 Z)
    (entry : ∀ i j, Module.finrank ℂ (line P j ⟶ X.obj (line P i)) = m i j) :
    ∃ p : Parameter, p.a = loopScalar P ∧
      ∃ h : Vertical (line P) X Edge, h.Normalized (lineBasis P) a p.d := by
  obtain ⟨M⟩ := Semisimple.exists_adjunctionFrame (line P) m P.labels
    (fun i => SimpleClass.of_rep _) (IsMultifusionCategory.semisimple ℂ) a entry
    (by decide +kernel) (by decide +kernel) (loopScalar P) (fun i => scalar _)
  exact normalize_edges (lineBasis P) M

abbrev regularSwap := RightAction.swap (line P 1) (line P 1)

/-- The two translations of the generator have the same self-duality
loop. Its quadratic equation follows from the adjacency matrix. -/
theorem regular_frame :
    ∃ p : Parameter, p.a = loopScalar P ∧ Nonempty (Frame (line P) (regularSwap P) p) := by
  let := pairing P
  let a := tensorRightAdjunction (line P 1) (line P 1)
  let u : tensorLeft (line P 1) ⊣ tensorLeft (line P 1) :=
    actionDualAdjunction P.C (line P 1) (line P 1)
  have w : η_ (line P 1) (line P 1) ≫ ε_ (line P 1) (line P 1) =
      loopScalar P • 𝟙 (𝟙_ P.C) := close P
  obtain ⟨p,t,h,nh⟩ := translation P a (tensorRightAdjunction_loop w) (fun i j => by
    change categoryTable ℂ P.labels i 1 j = _
    rw [P.table_eq])
  let := regularLinearModuleCategory ℂ (C := P.C)
  obtain ⟨r,d,g,ng⟩ := translation P u (actionDualAdjunction_loop P.C w) (fun i j => by
    change categoryTable ℂ P.labels 1 i j = _
    rw [P.table_eq]
    revert i j
    decide +kernel)
  have e : r = p := Parameter.ext (d.trans t.symm)
  subst p
  exact ⟨r,d,⟨⟨lineBasis P,h,g,a,u,flat_right _ _,flat_left _ _,nh,ng,
    ((RightAction.tensor ℂ (line P 1)).full_five (line P 1)).root_iso (rootIso P)⟩⟩⟩

end CatLib.RankFour.HaagerupH1
