/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:32:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LimitMatrix
public import CatLib.FusionCategory.Frobenius.RegularCoordinates

/-! # Simultaneous integrality of mixed tensors in the limit

There may be arbitrarily many Hom spaces. Each finite diagram sees
only finitely many of them. A single choice of transition matrices
works for every diagram, with inverse matrices in all input slots.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.UltraLimit
open Filter PlacePermutation Reynolds
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k ι : Type} [Field k] {U : Ultrafilter ι} {w : AbsoluteValue k ℝ≥0}
    {I : Type*} {d : I → ℕ}

structure BasisLimit (U : Ultrafilter ι) (w : AbsoluteValue k ℝ≥0)
    (g : ι → GroupTuple d k) (G : GroupTuple d (FieldLimit U w)) : Prop where
  forward : ∀ i, MatrixLimit U w (fun n => (g n i).val) (G i).val
  backward : ∀ i, MatrixLimit U w (fun n => (g n i).inv) (G i).inv

namespace BasisLimit
variable {g : ι → GroupTuple d k} {G : GroupTuple d (FieldLimit U w)}

theorem exists_of_bound (hf : ∀ i a b, ∃ C, ∀ᶠ n in U, w ((g n i).val a b) ≤ C)
    (hg : ∀ i a b, ∃ C, ∀ᶠ n in U, w ((g n i).inv a b) ≤ C) :
    ∃ G, BasisLimit U w g G := by
  choose H h₁ h₂ using fun i => MatrixLimit.invertible (fun n => g n i) (hf i) (hg i)
  exact ⟨H,h₁,h₂⟩

theorem restrict {J : Type} (h : BasisLimit U w g G) (c : J → I) :
    BasisLimit U w (d := d ∘ c) (fun n j => g n (c j)) (fun j => G (c j)) :=
  ⟨fun j => h.forward (c j),fun j => h.backward (c j)⟩

theorem inv (h : BasisLimit U w g G) : BasisLimit U w (fun n => (g n)⁻¹) G⁻¹ :=
  ⟨h.backward,h.forward⟩

end BasisLimit

variable {J S : Type} [Fintype J] {D : J → ℕ} {p q : S → J → ℕ}
    {g : ι → GroupTuple D k} {G : GroupTuple D (FieldLimit U w)}

theorem BasisLimit.power (h : BasisLimit U w g G) (r : J → ℕ) :
    MatrixLimit U w (fun n => tensorPower r (matrices (g n))) (tensorPower r (matrices G)) := by
  intro b c
  simp only [tensorPower, Matrix.of_apply]
  exact Specializes.prod _ fun j _ => Specializes.prod _ fun l _ =>
    h.forward j (b j l) (c j l)

theorem BasisLimit.action (h : BasisLimit U w g G)
    {x : ι → Entry D p q → k} {X : Entry D p q → FieldLimit U w}
    (hx : ∀ z, Specializes U w (fun n => x n z) (X z)) (z : Entry D p q) :
    Specializes U w (fun n => act p q (g n) (x n) z) (act p q G X z) := by
  obtain ⟨s,a,b⟩ := z
  have hm : MatrixLimit U w (fun n => part (x n) s) (part X s) :=
    fun i j => hx ⟨s,i,j⟩
  have e := ((h.power (p s)).mul hm).mul (h.inv.power (q s)) a b
  simp only [matrices_inv] at e
  exact e

theorem BasisLimit.integral (h : BasisLimit U w g G) (hw : IsNonarchimedean w)
    {x : ι → Entry D p q → k} {X : Entry D p q → FieldLimit U w}
    (hx : ∀ z, Specializes U w (fun n => x n z) (X z))
    (he : ∀ z, ∀ᶠ n in U, w (act p q (g n) (x n) z) ≤ 1) :
    ∀ z, absolute U hw (act p q G X z) ≤ 1 :=
  fun z => (h.action hx z).le hw (he z)

end CatLib.Frobenius.UltraLimit
