/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:22:24 +08:00
-/
module

public import CatLib.Classification.Modular.WittOrders

/-! # The fifty super-Witt classes in ranks at most five

Superization identifies the sixteen Ising residues, the two semions
and the two choices of semion in each mixed product. A section in
the independent Witt coordinates proves there are no further collisions.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open Witt SuperWitt WZW.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
local notation "p₂" => (Subtype.mk 2 Nat.prime_two : Nat.Primes)
local notation "J" => classOf Ising.model

namespace FiniteCoordinates

def project (a : FiniteCoordinates) : SuperFiniteCoordinates := (a.1.2,a.2)

/-- Keep the positively oriented semion as the lift of its residue. -/
def normalized (a : SuperFiniteCoordinates) : FiniteCoordinates :=
  ((if a.1 = 0 then 0 else 2,a.1),a.2)

@[simp] theorem project_normalized (a : SuperFiniteCoordinates) :
    project (normalized a) = a := rfl

end FiniteCoordinates

theorem baseChange_finiteCoordinates (a : FiniteCoordinates) :
    baseChange ℂ (finiteCoordinates a).val = (superFiniteCoordinates a.project).val := by
  obtain ⟨⟨a,b⟩,c,d,e⟩ := a
  change _ = baseChange ℂ (finiteCoordinates ((0,b),c,d,e)).val
  have z : baseChange ℂ (J) = 0 := by
    rw [← AddMonoidHom.mem_ker,baseChange_ker]
    exact AddSubgroup.mem_zmultiples _
  simp [z]

theorem baseChange_wittCoordinates (x : Fin 16 → ℤ) (a : FiniteCoordinates) :
    baseChange ℂ (wittCoordinates (x,a)).val = (superCoordinates (x,a.project)).val := by
  rw [wittCoordinates_val,map_add,baseChange_finiteCoordinates]
  rfl

/-- The vacuum, one semion, two lines at three and two lines at five. -/
abbrev SuperFiniteLabel := Unit ⊕ Unit ⊕ Bool ⊕ Bool

abbrev SuperLabel := SuperFiniteLabel ⊕ FreeLabel ⊕ FibLetter

def FiniteLabel.project : FiniteLabel → SuperFiniteLabel
  | .inl _ => .inl ()
  | .inr (.inl _) => .inr (.inl ())
  | .inr (.inr b) => .inr (.inr b)

def SuperFiniteLabel.lift : SuperFiniteLabel → FiniteLabel
  | .inl _ => .inl 0
  | .inr (.inl _) => .inr (.inl false)
  | .inr (.inr b) => .inr (.inr b)

def GeneratorLabel.project : GeneratorLabel → SuperLabel
  | .inl a => .inl a.project
  | .inr (.inl a) => .inr (.inl a)
  | .inr (.inr (a,_)) => .inr (.inr a)

namespace SuperLabel

def lift : SuperLabel → GeneratorLabel
  | .inl a => .inl a.lift
  | .inr (.inl a) => .inr (.inl a)
  | .inr (.inr a) => .inr (.inr (a,false))

@[simp] theorem project_lift (a : SuperLabel) : a.lift.project = a := by
  rcases a with (a|b|c)|(e|f) <;> rfl

def value (a : SuperLabel) : SuperWittGroup ℂ := baseChange ℂ a.lift.value

private theorem finite_project (i : FiniteLabel) :
    baseChange ℂ i.project.lift.value = baseChange ℂ i.value := by
  simp only [FiniteLabel.value,baseChange_finiteCoordinates]
  rw [(by decide +kernel : ∀ a : FiniteLabel,
    a.project.lift.coordinates.project = a.coordinates.project) i]

theorem project_value (a : GeneratorLabel) : a.project.value = baseChange ℂ a.value := by
  rcases a with i|(j|⟨u,b⟩)
  · exact finite_project i
  · rfl
  have h := finite_project (.inr (.inl b))
  change baseChange ℂ (FiniteLabel.value (.inr (.inl false))) = _ at h
  rw [FiniteLabel.semion,FiniteLabel.semion] at h
  change baseChange ℂ (FibLetter.value u + oriented false (primeLine p₂).val) =
    baseChange ℂ (FibLetter.value u + oriented b (primeLine p₂).val)
  rw [map_add,map_add,h]

private theorem normalized_free {x : WittGroup ℂ} (m : x ∈ freePart)
    (a : SuperFiniteCoordinates) :
    ∃ u, x + (finiteCoordinates (FiniteCoordinates.normalized a)).val =
      (wittCoordinates (u,FiniteCoordinates.normalized a)).val := by
  obtain ⟨u,h⟩ := Adjoint.smallCoordinates.surjective ⟨x,m⟩
  exact ⟨u,by rw [wittCoordinates_val,h]⟩

private theorem normalized (a : SuperLabel) :
    ∃ u b, a.lift.value = (wittCoordinates (u,FiniteCoordinates.normalized b)).val := by
  rcases a with i|(j|u)
  · refine ⟨0,i.lift.coordinates.project,?_⟩
    rw [wittCoordinates_val,map_zero,AddSubgroup.coe_zero,zero_add,
      (by decide +kernel : ∀ a : SuperFiniteLabel,
        FiniteCoordinates.normalized a.lift.coordinates.project = a.lift.coordinates) i]
    rfl
  · obtain ⟨v,h⟩ := normalized_free j.mem 0
    refine ⟨v,0,?_⟩
    rw [← h,show FiniteCoordinates.normalized 0 = 0 by decide,map_zero,AddSubgroup.coe_zero,add_zero]
    rfl
  obtain ⟨v,h⟩ := normalized_free u.mem (1,0,0,0)
  refine ⟨v,(1,0,0,0),?_⟩
  rw [← h]
  exact congrArg (_ + ·) (FiniteLabel.semion false).symm

theorem value_injective : Function.Injective value := by
  intro i j e
  obtain ⟨u,a,h⟩ := normalized i
  obtain ⟨v,b,t⟩ := normalized j
  rw [value,value,h,t,baseChange_wittCoordinates,baseChange_wittCoordinates,
    FiniteCoordinates.project_normalized,FiniteCoordinates.project_normalized] at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (superCoordinates.injective (Subtype.ext e))
  have w := GeneratorLabel.value_injective (h.trans t.symm)
  simpa using congrArg GeneratorLabel.project w

theorem card : Nat.card SuperLabel = 50 := by
  let := freeIndex_finite
  rw [SuperLabel,Nat.card_sum,Nat.card_eq_fintype_card (α:=SuperFiniteLabel),Nat.card_sum,
    FreeLabel.card,
    Nat.card_eq_fintype_card (α:=FibLetter)]
  decide

end SuperLabel
end CatLib.LowRankModular
