/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:12:38 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pointed.Gluing
public import CatLib.TwoCategory.StateSum.Pointed.Vertex

/-! # Boundary states and interfaces

Keep the color of every specified boundary edge. A boundary amplitude
sums over all compatible bulk extensions. Contracting along an interface
is a finite sum over boundary labels. Identity gluing uses their equality
and permits arbitrary complexes, including shared interior simplices.
The normalization divides by the gauge group of the union only once.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open Pointed.Pentagon
open scoped Classical
variable {V G H k I J : Type*} [Group G] [Group H] [Field k]
  [Fintype V] [Fintype G] [Fintype H] [Fintype I] [Fintype J]

/-- Boundary data are specified by a family of oriented edges. -/
def observe (p : I → V × V) (g : FieldData V G) : I → G :=
  fun i => g (p i).1 (p i).2

variable (M : Model G kˣ)

/-- Boundary wavefunction before vertex normalization. -/
def wave (C : Chain V) (p : I → V × V) (a : I → G) : k :=
  ∑ g : Ordinary C G, if observe p g.val.val = a then (amplitude M C g.val.val).val else 0

/-- Summing over the boundary recovers the unrestricted state sum. -/
theorem wave_sum [CharZero k] (C : Chain V) (p : I → V × V) :
    ((Fintype.card G : k) ^ Fintype.card (Active C))⁻¹ * ∑ a, wave M C p a = Z M C := by
  rw [normalization]
  unfold wave
  rw [Finset.sum_comm]
  simp

/-- A kernel joining two boundary state spaces, allowing different
gauge groups and arbitrarily many boundary edges. -/
def interface (N : Model H kˣ) (C D : Chain V) (p : I → V × V) (q : J → V × V)
    (K : (I → G) → (J → H) → k) : k :=
  ∑ a, ∑ b, wave M C p a * K a b * wave N D q b

theorem interface_expansion (N : Model H kˣ) (C D : Chain V) (p : I → V × V)
    (q : J → V × V) (K : (I → G) → (J → H) → k) :
    interface M N C D p q K =
      ∑ f : Ordinary C G, ∑ g : Ordinary D H, (amplitude M C f.val.val).val *
        K (observe p f.val.val) (observe q g.val.val) * (amplitude N D g.val.val).val := by
  unfold interface
  have a (x : I → G) : (∑ b, wave M C p x * K x b * wave N D q b) =
      ∑ g : Ordinary D H, wave M C p x * K x (observe q g.val.val) *
        (amplitude N D g.val.val).val := by
    unfold wave
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    simp [mul_ite]
  simp_rw [a]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ (α := Ordinary C G))]
  apply Finset.sum_congr rfl
  intro g _
  unfold wave
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  simp [ite_mul]

abbrev Shared (C D : Chain V) := {e : V × V // Edge C e.1 e.2 ∧ Edge D e.1 e.2}

def seam (C D : Chain V) : Shared C D → V × V := Subtype.val

omit [Fintype V] [Fintype G] in
theorem matching {C D : Chain V} (f : Ordinary C G) (g : Ordinary D G) :
    observe (seam C D) f.val.val = observe (seam C D) g.val.val ↔ Agree f g :=
  ⟨fun e x y a b => congrFun e ⟨(x,y),a,b⟩,
    fun h => funext fun i => h _ _ i.property.1 i.property.2⟩

/-- The transparent interface reproduces the bulk invariant, including
the normalization for edges and vertices shared by the two sides. -/
theorem transparent [CharZero k] (C D : Chain V) :
    ((Fintype.card G : k) ^ Fintype.card (Active (C ++ D)))⁻¹ *
      interface M M C D (seam C D) (seam C D) (fun a b => if a = b then 1 else 0) =
        Z M (C ++ D) := by
  rw [gluing,interface_expansion]
  congr 1
  let f (p : Ordinary C G × Ordinary D G) :=
    (amplitude M C p.1.val.val).val * (amplitude M D p.2.val.val).val
  let P (p : Ordinary C G × Ordinary D G) := Agree p.1 p.2
  let T := Finset.univ.filter P
  have h : ∑ a ∈ T, f a = ∑ a : Pairs C D G, f a.val :=
    Finset.sum_subtype T (by intro a; simp [T,P]) f
  refine Eq.trans ?_ h
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  simp [P, f, matching, mul_ite, ite_mul]

/-- Imposing fixed boundary colors by a projector commutes with a
bistellar move supported away from those edges. -/
theorem fixed_boundary {O : Chain V} {u : Fin 6 → V} (P Q : Patch O u)
    (s : Q.side = P.sideᶜ) (b : Q.pos = !P.pos) (p : I → V × V)
    (e : ∀ i, Edge O (p i).1 (p i).2) (a : I → G) :
    insertion M P.region (fun g => if observe p g = a then 1 else 0) =
      insertion M Q.region (fun g => if observe p g = a then 1 else 0) := by
  apply insertion_move M P Q s b
  intro g l h
  rw [show observe p g = observe p l from funext (fun i => h _ _ (e i))]

end CatLib.TwoCategory.StateSum
