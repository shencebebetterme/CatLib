/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:53:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NormalizedVertices

/-! # Bounding coefficients on a simple strand

A nonzero identity has size one once identity and composition are
integral. Closing a bounded arrow between a path column and a path
row then bounds the scalar entry, even if the frames vary with the
lattice.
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
    {k : Type} [Field k] [IsAlgClosed k] [FusionCategory k C] [∀ i, Simple (L i)]
    {d : FusionTree I × FusionTree I → ℕ} {w : AbsoluteValue k ℝ≥0}
open Filter Reynolds

variable (l : ℕ → Lattice k L d) (hr : StageBounds (fun n => (l n).sizes w))
    {x y : FusionTree I} {i : I}

include hr in
omit [Fintype I] [IsAlgClosed k] in
theorem simple_size (i : I) :
    ∀ᶠ n in atTop, (l n).sizes w (leaf i) (leaf i) (𝟙 (L i)) = 1 := by
  filter_upwards [hr.id (leaf i),hr.comp (leaf i) (leaf i) (leaf i)] with n hi hc
  have hp : 0 < (l n).sizes w (leaf i) (leaf i) (𝟙 (L i)) :=
    basisSize.pos w _ _ (id_nonzero (L i))
  have h := hc (𝟙 (L i)) (𝟙 (L i))
  rw [Category.id_comp] at h
  exact le_antisymm hi (le_of_mul_le_mul_right (by rw [one_mul]; exact h) hp)

include hr in
omit [Fintype I] in
theorem simple_bound {f : ℕ → (L i ⟶ L i)}
    (hf : Bounded (fun n => (l n).sizes w) (leaf i) (leaf i) f) :
    ∃ D, ∀ᶠ n in atTop, w (simpleScalar k (L i) (f n)) ≤ D := by
  obtain ⟨D,hD⟩ := hf
  refine ⟨D,?_⟩
  filter_upwards [simple_size l hr i,hD] with n hn hd
  change basisSize w (l n (leaf i) (leaf i)) _ ≤ D at hd
  change basisSize w (l n (leaf i) (leaf i)) _ = 1 at hn
  rw [← simpleScalar_smul_id k (f n),basisSize.smul,hn,mul_one] at hd
  exact hd

include hr in
omit [Fintype I] in
theorem coefficient_bound {c : ℕ → (L i ⟶ x.obj L)} {f : ℕ → (x.obj L ⟶ y.obj L)}
    {p : ℕ → (y.obj L ⟶ L i)}
    (hc : Bounded (fun n => (l n).sizes w) (leaf i) x c)
    (hf : Bounded (fun n => (l n).sizes w) x y f)
    (hp : Bounded (fun n => (l n).sizes w) y (leaf i) p) :
    ∃ D, ∀ᶠ n in atTop, w (simpleScalar k (L i) (c n ≫ f n ≫ p n)) ≤ D :=
  simple_bound l hr (hc.comp (hf.comp hp hr) hr)

variable {v : I → I → I → Type} [∀ i j t, Fintype (v i j t)]
    (hl : Function.Injective (fun i => SimpleClass.of (L i)))
    (u : ℕ → Vertices (k := k) L v)
    (hu : VertexBounds (fun n => (l n).sizes w) u)

include hr hu in
theorem coord_bound {f : ℕ → (x.obj L ⟶ y.obj L)}
    (hf : Bounded (fun n => (l n).sizes w) x y f)
    (z : Pairs (x.slots v) (y.slots v)) :
    ∃ D, ∀ᶠ n in atTop, w ((x.frame k hl (u n)).coord k
      (y.frame k hl (u n)) z (f n)) ≤ D := by
  have hc := (bounded_paths k hl u hr (fun i j l t => (hu i j l t).1)
    (fun i j l t => (hu i j l t).2) x z.1 z.2.1).1
  have hp := (bounded_paths k hl u hr (fun i j l t => (hu i j l t).1)
    (fun i j l t => (hu i j l t).2) y z.1 z.2.2).2
  simp only [coord_apply,Category.assoc]
  exact coefficient_bound l hr hc hf hp

end FusionTree
end CatLib.Frobenius
