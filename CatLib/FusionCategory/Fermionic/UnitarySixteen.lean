/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:41:23 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.UnitaryModels
public import CatLib.FusionCategory.Fermionic.UnitaryIsing
public import CatLib.FusionCategory.Fermionic.Fiber

/-! # Sixteen realized Witt classes of unitary modular extensions -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {B : SuperWitt.Model ℂ} {X Y Z : Witt.Model ℂ}

theorem Extends.rotate_positive (t : Extends B X)
    (x : Nonempty (GradedHilbert.UnitaryModel X.C)) (n : ℕ) :
    ∃ U : Witt.Model ℂ, Extends B U ∧ HasUnitary U ∧
      classOf U = classOf X + n • classOf Ising.model := by
  obtain ⟨I,u,f,d,q⟩ := unitary_generator
  induction n with
  | zero =>
    obtain ⟨U,u,r,e⟩ := t.unitary_target x
    exact ⟨U,r,u,by simpa using e⟩
  | succ n ih =>
    obtain ⟨V,v,b,w⟩ := ih
    obtain ⟨U,c,r,e⟩ := v.unitary_shift b.unitaryModel u.unitaryModel f d
    exact ⟨U,r,c,by rw [e,w,q,add_assoc,add_smul,one_smul]⟩

namespace UnitaryExtends
variable [CStarCategory B.C] [UnitaryMonoidalCategory B.C]

theorem rotate (h : UnitaryExtends B X) (n : ℕ) :
    ∃ U : Witt.Model ℂ, UnitaryExtends B U ∧
      classOf U = classOf X + n • classOf Ising.model := by
  obtain ⟨t,x⟩ := unitary_iff.mp h
  obtain ⟨U,r,u,e⟩ := t.rotate_positive x.unitaryModel n
  exact ⟨U,unitary_iff.mpr ⟨r,u⟩,e⟩

/-- Theorem 3.13. The targets have unitary modular ribbons and the
embeddings preserve daggers and twists and have unitary constraints. -/
theorem sixteen (h : UnitaryExtends B X) :
    ∃ U : Fin 16 → Witt.Model ℂ, (∀ i, UnitaryExtends B (U i)) ∧
      (∀ i, classOf (U i) = classOf X + i.val • classOf Ising.model) ∧
      Function.Injective (fun i => classOf (U i)) :=
  sixteen_of_rotate (classOf X) h.rotate

/-- Theorem 3.14. The constructed unitary closures exhaust even the
Witt classes of algebraic minimal extensions. -/
theorem spectrum (h : UnitaryExtends B X) (c : WittGroup ℂ) :
    (∃ Y : Witt.Model ℂ, UnitaryExtends B Y ∧ classOf Y = c) ↔
      ∃! i : Fin 16, c = classOf X + i.val • classOf Ising.model := by
  constructor
  · rintro ⟨Y,y,rfl⟩
    exact ((unitary_iff.mp h).1.spectrum _).mp ⟨Y,(unitary_iff.mp y).1,rfl⟩
  rintro ⟨i,rfl,_⟩
  exact h.rotate i.val

def equiv (h : UnitaryExtends B X) : Fin 16 ≃
    {c : WittGroup ℂ // ∃ Y : Witt.Model ℂ, UnitaryExtends B Y ∧ classOf Y = c} :=
  equivOfSpectrum (classOf X) h.spectrum

theorem card (h : UnitaryExtends B X) :
    Nat.card {c : WittGroup ℂ // ∃ Y : Witt.Model ℂ, UnitaryExtends B Y ∧ classOf Y = c} = 16 :=
  (Nat.card_congr h.equiv.symm).trans (Nat.card_fin 16)

end UnitaryExtends
end CatLib.Fermionic
