/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:57:14 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TransitionInterchangeSupport

/-! # Scalar change of basis for a permuting left action

When a left action permutes the labels and preserves the names of
slots, its changes of basis are diagonal. Concatenation multiplies the
two scalars, and naturality gives the ratio for each matrix entry.
-/

@[expose] public section
noncomputable section
namespace CatLib.Transition
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I S T k : Type*} [Field k] [DecidableEq I] [DecidableEq S] [DecidableEq T]
    {a : Transition I S} {b : Transition I T} {c : Transition I Unit}
    {d : I → S → k} {e : I → T → k}

def diagonal (d : I → S → k) : Crossing k I S Unit :=
  fun i p q => if p.1 = q.2 then d i p.1 else 0

def along (a : Transition I S) (d : I → S → k) (e : I → T → k) (i : I) (s : S × T) :=
  d i s.1 * e (a.target i s.1) s.2

/-- Equivariance of the endpoints under the permutation. -/
def Commutes (a : Transition I S) (c : Transition I Unit) : Prop :=
  ∀ i s, c.target (a.target i s) () = a.target (c.target i ()) s

omit [DecidableEq I] [DecidableEq S] [DecidableEq T] in
theorem Commutes.mul (p : Commutes a c) (q : Commutes b c) : Commutes (a.mul b) c := by
  rintro i ⟨s,t⟩
  exact (q _ _).trans (congrArg (fun j => b.target j t) (p i s))

omit [DecidableEq I] in
theorem Commutes.diagonal (p : Commutes a c) (i : I) (s : S × Unit) (t : Unit × S)
    (h : Transition.diagonal d i s t ≠ 0) :
    (a.mul c).target i s = (c.mul a).target i t := by
  simp [Transition.diagonal] at h
  simp [Transition.mul,h.1,p _ _]

namespace Frame
variable {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {N : I → C ⥤ C} {F G H : C ⥤ C}
    {P : Frame N (post F) a} {Q : Frame N (post G) b} {R : Frame N (pre H) c}
    [F.Additive] [G.Additive] [Fintype S] [Fintype T]

theorem diagonal_of_slots (p : Commutes a c)
    (h : ∀ i s, (P.mul R).inc i (s,()) =
      d i s • (R.mul P).inclusion i ((a.mul c).target i (s,())) ((),s)) :
    P.Exchanges R (diagonal d) := by
  apply represents_of_target p.diagonal
  rintro i ⟨s,_⟩
  simpa [diagonal,Fintype.sum_prod_type,ite_smul] using h i s

theorem Exchanges.along [G.Linear k]
    (p : P.Exchanges R (diagonal d)) (q : Q.Exchanges R (diagonal e)) (h : Commutes a c) :
    (P.join Q).Exchanges R (diagonal (Transition.along a d e)) := by
  rw [show diagonal (Transition.along a d e) = Crossing.mul a (diagonal d) (diagonal e) from ?_]
  · exact p.mul q h.diagonal
  funext i s t
  by_cases h : s.1.1 = t.2.1 <;> simp [h,diagonal,Transition.along,Crossing.mul,Prod.ext_iff,mul_ite,mul_comm]

theorem Exchanges.ratio {f : F ⟶ G} {m : Entries k I S T}
    (p : P.Exchanges R (diagonal d)) (q : Q.Exchanges R (diagonal e))
    (h : P.Represents Q (lift f) m) (z : ∀ i, 𝟙 (N i) ≠ 0)
    (supp : Supported a b m) (i : I) (s : S) (t : T)
    (v : (c.mul b).valid i ((),t) = true) :
    m i s t * e i t = d i s * m (c.target i ()) s t := by
  have g := p.naturality q h z i s () () t v
  have g' : ∀ u, (if a.target i s = b.target i u then m i s u else 0) = m i s u := by
    intro u
    by_cases hu : m i s u = 0
    · simp [hu]
    exact ite_eq_left (supp i s u hu).2.2
  simpa [g',diagonal,mul_ite,ite_mul] using g

end Frame
end CatLib.Transition
