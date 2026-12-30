/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:33:57 +08:00
-/
module

public import CatLib.Models.SlTwo.SixRecognition
public import CatLib.Modular.WZW.OddOrthogonal.Double

/-! # The adjoint sector of SU(2) at level six is self-reverse -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2.Six
open CategoryTheory MonoidalCategory FusionCenter Transitive Fermionic Complex
open scoped Classical ComplexConjugate
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open WZW.OrthogonalDiagram BraidTower TensorLink

def swap : Equiv.Perm (Fin 4) := Equiv.swap 1 2

theorem swap_rule : ∀ a b c, N (swap a) (swap b) (swap c) = N a b c := by decide

theorem swap_phase (i : Fin 4) : (phase (swap i))⁻¹ = phase i := by
  fin_cases i <;> norm_num [swap,Equiv.swap_apply_def,phase,inv_I]

variable {B : SuperWitt.Model ℂ}

def Sector.reverse (G : Sector B.C) (p : PositiveRibbon G.ribbon)
    (e : ribbonSimpleDimension G.ribbon (G.label 2) = (qdim 6 2 : ℂ)) : Sector B.reverse.C where
  label := swap.trans G.label
  ribbon := reverseRibbon (B:=B) G.ribbon
  unit := by rw [Equiv.trans_apply,show swap 0 = 0 by decide]; exact G.unit
  rule a b c := (G.rule _ _ _).trans (swap_rule a b c)
  twist i := by rw [Equiv.trans_apply,reverse_scalar,G.twist,swap_phase]
  dim := by
    rw [Equiv.trans_apply,show swap 1 = 2 by decide,reverse_positive (B:=B) p,
      ← p (G.label 2)]
    exact e

def Reversible (A : SuperWitt.Model ℂ) : Prop :=
  Nonempty (LinearBraidedEquivalence ℂ A.C A.reverse.C)

theorem Reversible.ising {Y : Witt.Model ℂ} (h : Reversible B) (e : Extends B Y) :
    ∃ i : Fin 16, 2 • Witt.classOf Y = i.val • Witt.classOf Ising.model :=
  double_of_reverse e (Classical.choice h)

theorem reversible (G : Sector B.C) (p : PositiveRibbon G.ribbon)
    (e : ribbonSimpleDimension G.ribbon (G.label 2) = (qdim 6 2 : ℂ)) : Reversible B :=
  G.recognition (Sector.reverse (B:=B) G p e)

section
local instance : BraidedFusionCategory ℂ (EvenPart 6) :=
  BraidedFusionCategory.ofExisting ℂ (EvenPart 6)

local instance : Fintype (SimpleClass (SU2 6)) := Fintype.ofEquiv _ (labels 6)
local instance : RigidCategory (EvenPart 6) := (adjoint 6).instRigidCategoryCategory

theorem sector_positive : PositiveRibbon (evenRibbon 6) := by
  apply (positiveRibbon_iff _).mpr
  intro x
  obtain ⟨i,rfl⟩ := (evenLabels 6).surjective x
  exact ⟨_,qdim_pos 6 _,even_dim 6 i⟩

def sector : Sector (EvenPart 6) where
  label := evenLabels 6
  ribbon := evenRibbon 6
  unit := evenLabels_zero 6
  rule a b c := by
    change categoryTable ℂ (evenLabels 6) a b c = _
    rw [even_categoryTable]
  twist a := by
    rw [even_twist]
    fin_cases a
    · exact twist_zero 6
    · exact t2
    · exact t4
    exact t6
  dim := even_dim 6 1

theorem equivalent (s : SuperCenter ℂ (EvenPart 6)) :
    let B : SuperWitt.Model ℂ := {C:=EvenPart 6,base:=s}
    Reversible B := by
  let B : SuperWitt.Model ℂ := {C:=EvenPart 6,base:=s}
  have e : ribbonSimpleDimension (evenRibbon 6) (evenLabels 6 2) = (qdim 6 2 : ℂ) := by
    rw [even_dim]
    exact congrArg Complex.ofReal (qdim_reflect 6 2)
  exact reversible (B:=B) sector sector_positive e

theorem double : ∃ i : Fin 16,
    2 • Witt.classOf (wittModel 6) = i.val • Witt.classOf Ising.model := by
  obtain ⟨s⟩ := slight_even (k:=6) (m:=1) rfl
  let B : SuperWitt.Model ℂ := {C:=EvenPart 6,base:=s}
  exact Reversible.ising (B:=B) (equivalent s) (even_extension 6 s (by decide))

end
end CatLib.SlTwo.SU2.Six
