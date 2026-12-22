/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:33:04 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicOrbit.Parameters

/-! # A basis evaluation determines an alternating double parameter on a Klein subgroup -/

@[expose] public section
noncomputable section
namespace CatLib.DoubleTriple.Alternating
variable {G k : Type} [Group G] [Field k]
variable {P Q : DoubleTriple (fun _ _ _ : G => (1 : kˣ))}
variable (p : P.Alternating) (q : Q.Alternating) {a b : G}

include p in
theorem swap_value (u v : G) : P.B u v = (P.B v u)⁻¹ :=
  (congrArg (fun T => T.B u v) p.1).symm

include p in
theorem multiply (u v t : G) (x : u ∈ P.K) (y : v ∈ P.K) (z : t ∈ P.K) :
    P.B u (v*t) = P.B u v * P.B u t := by
  rw [p.subgroups] at y z
  simpa [doubleTheta] using (P.rows.mul x y z).symm

include p in
theorem right_one (u : G) (h : u ∈ P.K) : P.B u 1 = 1 := by
  have e := p.multiply u 1 1 h P.K.one_mem P.K.one_mem
  rw [mul_one] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

include p in
theorem sign (ha : a ∈ P.K) (hb : b ∈ P.K) (sq : b*b=1) :
    P.B a b = 1 ∨ P.B a b = -1 := by
  have e : (P.B a b : k)^2 = 1 := by
    rw [pow_two,← Units.val_mul,← p.multiply a b b ha hb hb,sq,p.right_one a ha,Units.val_one]
  exact (sq_eq_one_iff.mp e).imp Units.ext Units.ext

include p q in
theorem ext_two (e : P.K = Q.K) (ha : a ∈ P.K) (hb : b ∈ P.K)
    (all : ∀ x ∈ P.K, x=1 ∨ x=a ∨ x=b ∨ x=a*b) (v : P.B a b = Q.B a b) : P = Q := by
  have ma : a ∈ Q.K := e ▸ ha
  have mb : b ∈ Q.K := e ▸ hb
  have row (x : G) (hx : x ∈ P.K) (l : P.B x a = Q.B x a) (r : P.B x b = Q.B x b)
      (y : G) (hy : y ∈ P.K) : P.B x y = Q.B x y := by
    have t : x ∈ Q.K := e ▸ hx
    rcases all y hy with rfl|rfl|rfl|rfl
    · rw [p.right_one x hx,q.right_one x t]
    · exact l
    · exact r
    · rw [p.multiply _ _ _ hx ha hb,q.multiply _ _ _ t ma mb,l,r]
  have rev : P.B b a = Q.B b a := by rw [p.swap_value b a,q.swap_value b a,v]
  have x := row a ha ((p.2 _ ha).trans (q.2 _ ma).symm) v
  have y := row b hb rev ((p.2 _ hb).trans (q.2 _ mb).symm)
  have eq := p.subgroups.symm.trans (e.trans q.subgroups)
  apply DoubleTriple.ext e eq
  funext u w
  by_cases h : u ∈ P.K ∧ w ∈ P.H
  · rw [← p.subgroups] at h
    exact row u h.1 (by rw [p.swap_value u a,q.swap_value u a,x u h.1])
      (by rw [p.swap_value u b,q.swap_value u b,y u h.1]) w h.2
  exact (P.outside h).trans (Q.outside (by rwa [← e,← eq])).symm

end CatLib.DoubleTriple.Alternating