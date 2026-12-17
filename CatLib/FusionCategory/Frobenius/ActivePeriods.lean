/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:04:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordSamples
public import CatLib.FusionCategory.Frobenius.FramedPeriods

/-! # Joint period choices on all active four-disk attachments -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits IndTensor Semisimple
open BraidCoinvariants BraidCoinvariants.IndAlgebra ColoredBraid
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]

open Dilation
variable {I : Type} [Fintype I] (F : I → C) [HasBiproduct F]


open groupCohomology Boundary Sphere
variable {J' : Type*} [Fintype J'] (τ : I ≃ J') {n r : ℕ} {w : Fin n → J'}
    (t : BraidingTwist C) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Colored r w) V)

local notation "c" => content w ∘ τ
local notation "A" => Rep.of σ.dual
local notation "f" => standard τ r (w := w)




structure Partition (d : I → ℕ) where
  first : Index I
  second : Index I
  third : Index I
  last : Index I
  active : Active d first second third last

private theorem content_inj {a b : Index I} (h : a.2.val = b.2.val) : a = b := by
  obtain ⟨m,x,hx⟩ := a
  obtain ⟨k,y,hy⟩ := b
  change x = y at h
  subst y
  have eq := (weight_of_mem hx).symm.trans (weight_of_mem hy)
  subst k
  rfl

instance finite_partitions (d : I → ℕ) : Finite (Partition d) := by
  let B := Σ i : Fin (weight d + 1), ↥(contents I i.val)
  let pack (a : Index I) (h : a.1 ≤ weight d) : B := ⟨⟨a.1,Nat.lt_succ_of_le h⟩,a.2⟩
  let seq (p : Partition d) : B × B × B × B := by
    have e := congrArg weight p.active.2.2.2.2
    rw [weight_add,weight_add,weight_add,weight_of_mem p.first.2.property,
      weight_of_mem p.second.2.property,weight_of_mem p.third.2.property,
      weight_of_mem p.last.2.property] at e
    exact (pack p.first (by omega),pack p.second (by omega),pack p.third (by omega),
      pack p.last (by omega))
  let entries (z : B) : I → ℕ := z.2.val
  apply Finite.of_injective seq
  rintro ⟨a,b,j,e,h⟩ ⟨a',b',j',e',h'⟩ eq
  have ha : a = a' := content_inj (congrArg (fun z => entries z.1) eq)
  have hb : b = b' := content_inj (congrArg (fun z => entries z.2.1) eq)
  have hj : j = j' := content_inj (congrArg (fun z => entries z.2.2.1) eq)
  have he : e = e' := content_inj (congrArg (fun z => entries z.2.2.2) eq)
  subst a' b' j' e'
  rfl

def Partition.loop (p : Partition c) : Ordered r 4 →* Colored r w :=
  f p.first p.second p.third p.last p.active

def Partition.turn (p : Partition c) : Partition c :=
  let ⟨ha,hb,hj,he,eq⟩ := p.active
  ⟨p.last,p.first,p.second,p.third,he,ha,hb,hj,eq.trans (by ac_rfl)⟩

def Reversible (N : Normalizations τ σ) : Prop :=
  ∀ (p : Partition c) (a u v : Colored r w),
    Four.Exchange (p.loop τ) ((p.turn τ).loop τ) a u v →
    ∀ b' : cocycles₁ A, σ.dual a
      ((N _ _ _ _ p.active).period (restrict b' (p.loop τ))) +
      (N _ _ _ _ (p.turn τ).active).period (restrict b' ((p.turn τ).loop τ)) = 0

theorem reversible [FiniteDimensional ℂ V] (hr : 0 < r) (ss : SliceSemisimple τ σ) :
    ∃ N : Normalizations τ σ, Reversible τ σ N := by
  let : FiniteDimensional ℂ (Rep.of σ.dual) :=
    inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ V))
  obtain ⟨N,hN⟩ := Four.framed_periods A hr (Partition.loop τ (w := w))
    (fun p => ss _ _ _ _ p.active)
  exact ⟨fun a b d e h => N ⟨a,b,d,e,h⟩,fun p => hN _ (p.turn τ)⟩

end CatLib.Frobenius.Disk
