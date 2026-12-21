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

namespace UnitaryExtends
variable [CStarCategory B.C] [UnitaryMonoidalCategory B.C]

theorem rotate (h : UnitaryExtends B X) (n : ℕ) :
    ∃ U : Witt.Model ℂ, UnitaryExtends B U ∧
      classOf U = classOf X + n • classOf Ising.model := by
  obtain ⟨I,u,f,d,q⟩ := unitary_generator
  induction n with
  | zero => exact ⟨X,h,by simp⟩
  | succ n ih =>
    obtain ⟨V,v,w⟩ := ih
    obtain ⟨U,r,e⟩ := v.shift u f d
    exact ⟨U,r,by rw [e,w,q,add_assoc,add_smul,one_smul]⟩

/-- Theorem 3.13. The targets have unitary modular ribbons and the
embeddings preserve daggers and twists and have unitary constraints. -/
theorem sixteen (h : UnitaryExtends B X) :
    ∃ U : Fin 16 → Witt.Model ℂ, (∀ i, UnitaryExtends B (U i)) ∧
      (∀ i, classOf (U i) = classOf X + i.val • classOf Ising.model) ∧
      Function.Injective (fun i => classOf (U i)) := by
  choose U e d using fun i : Fin 16 => h.rotate i.val
  refine ⟨U,e,d,fun i j eq => distinct ?_⟩
  exact add_left_cancel ((d i).symm.trans (eq.trans (d j)))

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
    {c : WittGroup ℂ // ∃ Y : Witt.Model ℂ, UnitaryExtends B Y ∧ classOf Y = c} := by
  let f : Fin 16 → {c : WittGroup ℂ // ∃ Y : Witt.Model ℂ, UnitaryExtends B Y ∧ classOf Y = c} :=
    fun i => ⟨classOf X + i.val • classOf Ising.model, h.rotate i.val⟩
  refine Equiv.ofBijective f ⟨fun i j eq => distinct (add_left_cancel (congrArg Subtype.val eq)), ?_⟩
  intro c
  obtain ⟨i,hi,_⟩ := (h.spectrum c.val).mp c.property
  exact ⟨i,Subtype.ext hi.symm⟩

theorem card (h : UnitaryExtends B X) :
    Nat.card {c : WittGroup ℂ // ∃ Y : Witt.Model ℂ, UnitaryExtends B Y ∧ classOf Y = c} = 16 :=
  (Nat.card_congr h.equiv.symm).trans (Nat.card_fin 16)

end UnitaryExtends
end CatLib.Fermionic
