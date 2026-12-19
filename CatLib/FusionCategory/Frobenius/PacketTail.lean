/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:12:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketCrossing
public import CatLib.FusionCategory.Frobenius.PacketCommutant

/-! # Compatibility with twists among the remaining marks -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q

open Defect
local notation "T" => bothEnds (S := S) n r

/-- Any chosen collection of twists on the remaining marks can be tested. -/
def tailValues (p q : S) (A : Set (S × S)) : Submodule ℂ B :=
  localValues B p q ⊓ ⨅ a : S, ⨅ d : S, ⨅ (_ : q < a), ⨅ (_ : a < d), ⨅ (_ : (a,d) ∈ A),
    (allValues B p q).comap (B.ρ (T a d)⁻¹ - 1)

def tailMaps (p q : S) (A : Set (S × S)) : Submodule ℂ (commutant B p q) where
  carrier := {f | ∀ a d : S, q < a → a < d → (a,d) ∈ A → ∀ x : B,
    f.val (B.ρ (T a d)⁻¹ x) = B.ρ (T a d)⁻¹ (f.val x)}
  zero_mem' := by intro a d _ _ _ x; simp
  add_mem' := by
    intro f g hf hg a d qa ad mem x
    simp [hf a d qa ad mem x,hg a d qa ad mem x]
  smul_mem' := by
    intro t f hf a d qa ad mem x
    simp [hf a d qa ad mem x]

theorem tailValues_empty :
    tailValues B p q ∅ = localValues B p q := by
  apply le_antisymm inf_le_left
  refine le_inf le_rfl ?_
  apply le_iInf
  intro a
  exact le_iInf fun d => le_iInf fun _ => le_iInf fun _ => le_iInf fun h => (False.elim h)

theorem tailMaps_empty : tailMaps B p q ∅ = ⊤ := by
  apply top_unique
  intro f _ a d _ _ h
  exact False.elim h

variable {B} (ok : S ⊆ Finset.Icc 1 n) (pq : Gap p q) (first : ∀ i : S, p ≤ i)
    (A : Set (S × S))

theorem push_global (f : commutant B p q) {u : B} (hu : u ∈ allValues B p q) :
    f.val u ∈ allValues B p q := by
  obtain ⟨v,h⟩ := hu
  refine ⟨f.val v,fun i hi => ?_⟩
  rw [← f.property i,← map_sub]
  exact congrArg f.val (h i hi)

include ok pq first

theorem global_tail : allValues B p q ≤ tailValues B p q A := by
  intro u hu
  rw [tailValues,Submodule.mem_inf]
  refine ⟨values_le B hu,?_⟩
  simp only [Submodule.mem_iInf,Submodule.mem_comap]
  intro a d qa ad _
  obtain ⟨v,h⟩ := hu
  have e (i : S) (hi : i ∈ active p q) :
      transform (0 : cocycles₁ B) (D i) v = u + v := by
    change B.ρ (D i) v - 0 = u + v
    rw [sub_zero]
    exact eq_add_of_sub_eq (h i hi)
  have t := difference_value ok pq first qa ad 0 v (u+v) e
  rw [add_sub_cancel_right] at t
  exact t

theorem projected_tail (size : 5 ≤ S.card) (s : Defect.Section B)
    (f : tailMaps B p q A) (t : compatible s p q) :
    f.val.val t.val.1 ∈ tailValues B p q A := by
  rw [tailValues,Submodule.mem_inf]
  refine ⟨push_value (M := fun i => B.ρ (D i)) f.val (into_local s ok size t),?_⟩
  simp only [Submodule.mem_iInf,Submodule.mem_comap]
  intro a d qa ad mem
  obtain ⟨v,h⟩ := t.property
  let b := s.lift t.val.2
  let u := t.val.1
  have e (i : S) (hi : i ∈ active p q) :
      transform b (D i) v = u + v := by
    change B.ρ (D i) v - b (D i) = u + v
    have eq : B.ρ (D i) v - v = u + b (D i) := h i hi
    rw [eq_add_of_sub_eq eq]
    abel
  have g := difference_value ok pq first qa ad b v (u+v) e
  rw [add_sub_cancel_right] at g
  change B.ρ (T a d)⁻¹ (f.val.val u) - f.val.val u ∈ allValues B p q
  rw [← f.property a d qa ad mem,← map_sub f.val.val]
  exact push_global f.val g

end CatLib.Frobenius.External.Chord.PacketTest
