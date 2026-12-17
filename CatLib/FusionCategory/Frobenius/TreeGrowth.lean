/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:47:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FusionTree

/-! # Bounds along each fixed fusion tree

The lattice at stage n need only control each fixed operation
eventually. Inclusion and projection bounds propagate independently
through the tree. No uniform bound over all words is used.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits Semisimple FusionCenter Module TreeFrame
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace FusionTree
variable {C : Type*} [Category* C] {I : Type} [Fintype I] {L : I → C}
    {v : I → I → I → Type} [∀ i j l, Fintype (v i j l)]

open Filter
section Estimates
variable [MonoidalCategory C]

abbrev Sizes (L : I → C) := ∀ x y : FusionTree I, (x.obj L ⟶ y.obj L) → ℝ≥0

def Bounded (r : ℕ → Sizes L) (x y : FusionTree I) (f : ℕ → (x.obj L ⟶ y.obj L)) :=
  ∃ D, ∀ᶠ n in atTop, r n x y (f n) ≤ D

structure StageBounds (r : ℕ → Sizes L) : Prop where
  id : ∀ x, ∀ᶠ n in atTop, r n x x (𝟙 _) ≤ 1
  comp : ∀ x y z, ∀ᶠ n in atTop, ∀ f g,
    r n x z (f ≫ g) ≤ r n x y f * r n y z g
  tensor : ∀ x y a b, ∀ᶠ n in atTop, ∀ f g,
    r n (node x a) (node y b) (f ⊗ₘ g) ≤ r n x y f * r n a b g

variable {r : ℕ → Sizes L} (hr : StageBounds r)
    {x y z a b : FusionTree I} {f : ℕ → (x.obj L ⟶ y.obj L)}

omit [Fintype I] in
theorem Bounded.comp {g : ℕ → (y.obj L ⟶ z.obj L)} (hf : Bounded r x y f)
    (hg : Bounded r y z g) (hr : StageBounds r) :
    Bounded r x z (fun n => f n ≫ g n) := by
  obtain ⟨D,hD⟩ := hf
  obtain ⟨E,hE⟩ := hg
  refine ⟨D*E,?_⟩
  filter_upwards [hD,hE,hr.comp x y z] with n hd he hc
  exact (hc _ _).trans (mul_le_mul' hd he)

omit [Fintype I] in
theorem Bounded.tensor {g : ℕ → (a.obj L ⟶ b.obj L)} (hf : Bounded r x y f)
    (hg : Bounded r a b g) (hr : StageBounds r) :
    Bounded r (node x a) (node y b) (fun n => f n ⊗ₘ g n) := by
  obtain ⟨D,hD⟩ := hf
  obtain ⟨E,hE⟩ := hg
  refine ⟨D*E,?_⟩
  filter_upwards [hD,hE,hr.tensor x y a b] with n hd he hc
  exact (hc _ _).trans (mul_le_mul' hd he)

end Estimates

variable (k : Type*) [Field k] [FusionCategory k C] [∀ i, Simple (L i)]
    (hl : Function.Injective (fun i => SimpleClass.of (L i)))
    (u : ℕ → ∀ i j, TreeFrame L (L i ⊗ L j) (v i j))
    {r : ℕ → Sizes L} (hr : StageBounds r)
    (hc : ∀ i j l t, Bounded r (leaf l) (node (leaf i) (leaf j))
      (fun n => (u n i j).col l t))
    (hp : ∀ i j l t, Bounded r (node (leaf i) (leaf j)) (leaf l)
      (fun n => (u n i j).row l t))

include hr hc hp

theorem bounded_paths (x : FusionTree I) (i : I) (j : x.slots v i) :
    Bounded r (leaf i) x (fun n => (x.frame k hl (u n)).col i j) ∧
    Bounded r x (leaf i) (fun n => (x.frame k hl (u n)).row i j) := by
  induction x generalizing i with
  | leaf a =>
    have e : i = a := (show PLift (i = a) from j).down
    subst a
    exact ⟨⟨1,hr.id (leaf i)⟩,⟨1,hr.id (leaf i)⟩⟩
  | node x y hx hy =>
    change Paths (x.slots v) (y.slots v) v i at j
    obtain ⟨⟨⟨a,s⟩,⟨b,t⟩⟩,l⟩ := j
    obtain ⟨cs,ps⟩ := hx a s
    obtain ⟨ct,pt⟩ := hy b t
    exact ⟨(hc a b i l).comp (cs.tensor ct hr) hr,
      (ps.tensor pt hr).comp (hp a b i l) hr⟩

theorem bounded_units (x y : FusionTree I) (z : Pairs (x.slots v) (y.slots v)) :
    Bounded r x y (fun n => (x.frame k hl (u n)).unitMap k (y.frame k hl (u n)) z) :=
  (bounded_paths k hl u hr hc hp x z.1 z.2.1).2.comp
    (bounded_paths k hl u hr hc hp y z.1 z.2.2).1 hr

end FusionTree
end CatLib.Frobenius
