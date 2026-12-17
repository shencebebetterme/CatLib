/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:39:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CyclicContraction

/-! # Edge operations in a finite tensor contraction

An assignment uses the basis index type of each edge. Keeping two
independent assignments distinguishes the ends of a loop. A vertex
depends only on its output and input slots. Joining removes a single
output of the first vertex and a single input of the second.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open Function
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {E : Type} [DecidableEq E] {D : E → Type} [∀ e, Fintype (D e)]
    {k : Type} [Field k]

abbrev Labels {E : Type} (D : E → Type) := ∀ e, D e
abbrev Table {E : Type} (D : E → Type) (k : Type) := Labels D → Labels D → k

def Supported (O I : Finset E) (f : Table D k) :=
  ∀ {x y z t : Labels D}, (∀ e ∈ O, x e = z e) → (∀ e ∈ I, y e = t e) → f x y = f z t

def join (e : E) (f g : Table D k) : Table D k := fun x y =>
  ∑ i, f (update x e i) y * g x (update y e i)

def loop (e : E) (f : Table D k) : Table D k := fun x y =>
  ∑ i, f (update x e i) (update y e i)

variable {O I R S : Finset E} {f g : Table D k} {e : E}

omit [∀ e, Fintype (D e)] in
theorem agrees {x y : Labels D} (a : D e) (h : ∀ i ∈ O.erase e, x i = y i) :
    ∀ i ∈ O, update x e a i = update y e a i := by
  intro i hi
  by_cases he : i = e
  · subst i; simp
  · rw [update_of_ne he,update_of_ne he]
    exact h _ (Finset.mem_erase.mpr ⟨he,hi⟩)

omit [Field k] [∀ e, Fintype (D e)] in
theorem Supported.drop_out (h : Supported O I f) (he : e ∉ O)
    (x y : Labels D) (a : D e) : f (update x e a) y = f x y :=
  h (fun i hi => update_of_ne (fun h : i = e => he (h ▸ hi)) a x) (fun _ _ => rfl)

omit [Field k] [∀ e, Fintype (D e)] in
theorem Supported.drop_in (h : Supported O I f) (he : e ∉ I)
    (x y : Labels D) (a : D e) : f x (update y e a) = f x y :=
  h (fun _ _ => rfl) (fun i hi => update_of_ne (fun h : i = e => he (h ▸ hi)) a y)

omit [DecidableEq E] [∀ e, Fintype (D e)] in
theorem Supported.scale (h : Supported O I f) (a : k) : Supported O I (a • f) :=
  fun hx hy => congrArg (a * ·) (h hx hy)

theorem Supported.join (hf : Supported O I f) (hg : Supported R S g) (e : E) :
    Supported (O.erase e ∪ R) (I ∪ S.erase e) (Contraction.join e f g) := by
  intro x y z t hx hy
  exact Finset.sum_congr rfl fun i _ =>
    congrArg₂ (· * ·)
      (hf (agrees i fun j hj => hx j (Finset.mem_union_left _ hj))
        (fun j hj => hy j (Finset.mem_union_left _ hj)))
      (hg (fun j hj => hx j (Finset.mem_union_right _ hj))
        (agrees i fun j hj => hy j (Finset.mem_union_right _ hj)))

theorem Supported.loop (hf : Supported O I f) (e : E) :
    Supported (O.erase e) (I.erase e) (Contraction.loop e f) := by
  intro x y z t hx hy
  exact Finset.sum_congr rfl fun i _ => hf (agrees i hx) (agrees i hy)

end CatLib.Frobenius.Contraction
