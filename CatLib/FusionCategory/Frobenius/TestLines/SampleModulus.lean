/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:27:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TestLines.SimpleCollisions

/-! # Avoiding collisions at every conjugate of each sample
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal.Line
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Polynomial
variable {k E J : Type} [Field k] [Field E] [Finite J]
    {H D : k[X]} {P : Ideal k[X]} {u : J → k[X]}

variable {n : ℕ} {f g : Fin n → k[X]} {z : Fin n → k}
    {a b : Option (Edge n)} {i j : Fin n}

open CatLib.Frobenius.External.Companion.Affine ColoredCoordinates ColoredCoordinates.RootFrame

variable {I : Type} [Fintype I] [Nonempty I] {F : I → Type}
    [∀ i, Field (F i)] [∀ i, Algebra k (F i)]

theorem safe_polynomial (h : Irreducible H)
    (r : k[X] →+* E) (m : r H = 0) (t : Injective (r ∘ f)) : Safe H f := by
  intro L _ s e i j z
  have v : s (f i - f j) = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr z)
  rcases h.isCoprime_or_dvd (f i - f j) with c|d
  · obtain ⟨a,b,q⟩ := c.map s
    rw [e,v,mul_zero,mul_zero,zero_add] at q
    exact (zero_ne_one q).elim
  exact t (sub_eq_zero.mp ((map_sub r _ _).symm.trans (mapped_zero r d m)))

omit [Nonempty I] in
theorem sample_modulus (P : ∀ i, PowerBasis k (F i))
    (h : ∀ i, Injective fun j => aeval (P i).gen (f j)) :
    ∃ H : k[X], H ≠ 0 ∧ Safe H f ∧ ∀ i, aeval (P i).gen H = 0 := by
  let d := fun i => minpoly k (P i).gen
  have m (i) : Irreducible (d i) := minpoly.irreducible (P i).isIntegral_gen
  refine ⟨∏ i, d i,Finset.prod_ne_zero_iff.mpr (fun i _ => (m i).ne_zero),?_,?_⟩
  · intro E _ s e
    rw [map_prod] at e
    obtain ⟨i,_,t⟩ := Finset.prod_eq_zero_iff.mp e
    exact safe_polynomial (m i) (aeval (P i).gen).toRingHom (minpoly.aeval _ _) (h i) s t
  intro i
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval _ _)

theorem clean_interpolate [Finite k] (P : ∀ i, PowerBasis k (F i))
    (inj : Injective fun i => (P i).dim) (x : ∀ i, Fin n → F i) (h : ∀ i, Injective (x i))
    (size : 3 ≤ n) (large : Nat.card (Option (Edge n)) < Nat.card k) (s : GoodSlope z) :
    ∃ v : Fin n → k[X], Clean v ∧ ∀ i j, aeval (P i).gen (v j) = x i j := by
  choose f _ ev using fun j => interpolate P inj fun i => x i j
  obtain ⟨H,nz,safe,m⟩ := sample_modulus (f := f) P fun i a b e =>
    h _ ((ev a i).symm.trans (e.trans (ev b i)))
  obtain ⟨v,c,u⟩ := clean size large s nz safe
  refine ⟨v,c,fun i j => ?_⟩
  have q : aeval (P i).gen (v j - f j) = 0 :=
    mapped_zero (aeval (P i).gen).toRingHom (u j) (m i)
  rw [map_sub,ev] at q
  exact sub_eq_zero.mp q

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal.Line
