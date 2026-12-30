/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:19:04 +08:00
-/
module

public import CatLib.Models.IzumiXu.Center.Lines
public import CatLib.FusionCategory.FusionMultiplicity.MonomialLine
public import CatLib.FusionCategory.Center.Invertible
public import CatLib.FusionCategory.Grading.CentralPointed
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence

/-! # All invertible objects in the Izumi–Xu centers

The diagonal support of the fusion law rules out any further lift of an
invertible simple. The two nontrivial central lines both have self-braiding
σ(ω), a primitive third root of unity.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Double
open CategoryTheory MonoidalCategory FusionCenter FusionMultiplicity
open scoped Classical
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096

variable (s : Branch) (σ : ℂ ≃+* ℂ)
local notation "C" => Galois.Space s σ
local notation "Z" => Center C
local notation "L" => Galois.labels s σ

theorem fp (a : Label) : fusionFPDim ℂ (L a).rep = dimension s a := by
  have h : categoryTable ℂ (Galois.labels s σ) = categoryTable ℂ (labels s) := by
    rw [Galois.table]
    exact funext fun i => funext fun j => funext fun k => (table s i j k).symm
  rw [← categoryTable_fpDim ℂ, h, (character s).fpDim_eq]

theorem base_invertible (i : SimpleClass C) :
    IsTensorInvertible i.rep ↔ ∃ g : Fin 3, i = L g.castSucc := by
  obtain ⟨a,rfl⟩ := (L).surjective i
  constructor
  · intro hi
    have d := fusionFPDim_rep_of_invertible ℂ _ hi
    rw [fp] at d
    have h : a.val < 3 := by
      by_contra! ha
      have e : a = 3 := by omega
      rw [e,dimension,ite_eq_left rfl] at d
      have := t_pos s
      cases s <;> norm_num [Branch.mult] at d <;> linarith
    exact ⟨⟨a.val,h⟩,rfl⟩
  · rintro ⟨g,h⟩
    apply tensorInvertible_of_fusionFPDim_sq ℂ
    rw [h,fp,dimension,ite_eq_right (show g.castSucc ≠ (3 : Label) by fin_cases g <;> decide),one_pow]

instance central_simple (g : Fin 3) : Simple (central s σ g) :=
  Rules.MonomialCrossing.simple_line (hexagon s σ g) (g := g.castSucc) (fun _ => Iff.rfl)

theorem underlying (g : Fin 3) : (central s σ g).1 = Galois.line s σ g.castSucc := rfl

def forgetIso (g : Fin 3) : (L g.castSucc).rep ≅ (central s σ g).1 := by
  let : Simple (Galois.line s σ g.castSucc) := GradedVec.simple_line ℂ _
  exact SimpleClass.repOfIso (Galois.line s σ g.castSucc)

theorem invertible (g : Fin 3) : IsTensorInvertible (central s σ g) :=
  (invertible_iff _).mpr (((base_invertible s σ _).mpr ⟨g,rfl⟩).of_iso (forgetIso s σ g))

theorem self (g : Fin 3) :
    (β_ (central s σ g) (central s σ g)).hom = σ (omega ^ (g.val*g.val)) • 𝟙 _ := by
  apply Rules.MonomialCrossing.self_braiding (hexagon s σ g) (g := g.castSucc) (fun _ => Iff.rfl)
  intro c u _
  change σ (omega ^ frequency g.castSucc g.castSucc) = _
  simp [frequency,g.isLt]

end CatLib.IzumiXu.Double
