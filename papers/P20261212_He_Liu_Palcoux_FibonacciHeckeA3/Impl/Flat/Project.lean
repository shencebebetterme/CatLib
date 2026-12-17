/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.Validate

/-! # Contracting an output leg before transport

The last edge of the X₆ path has a block with 19³ entries. Only
the pairings of the output with each of the two root rows occur
in associativity. Contracting the inverse crossing first suffices
to check those four products.
-/

@[expose] public section
namespace CatLib.MoritaClassification.Flat
open AlgebraX5 AlgebraX5.Quad CatLib.Connection Finset
set_option maxHeartbeats 1400000

variable {a b c : ℕ} (r : Block 1 1 a)

def project (X : Block a b c) : Block 1 b c where
  t _ i j := total a fun k => (r.t 0 0 k).mul (X.t k i j)
  limit := a * (6*r.limit*X.limit)
  bound _ i j := Bound.total fun k => (r.bound 0 0 k).mul (X.bound k i j)

def projectTerm (t : Term a b c) : Term 1 b c :=
  ⟨t.n,t.m,t.l,⟨project r t.D.x,t.D.y,t.D.z⟩,t.source⟩

theorem project_term (t : Term a b c) (i : Fin b) (j : Fin c) :
    let p := projectTerm r t
    ((p.D.act p.source).t 0 i j).val = ∑ k, (r.t 0 0 k).val * ((t.D.act t.source).t k i j).val := by
  simp only [projectTerm,Legs.act,project,val_total,val_mul,mul_sum,sum_mul]
  conv_lhs => arg 2; ext w; arg 2; ext v; rw [sum_comm]
  conv_lhs => arg 2; ext w; rw [sum_comm]
  rw [sum_comm]
  iterate 4 apply sum_congr rfl; intro _ _
  ring

theorem project_act (ts : List (Term a b c)) (i : Fin b) (j : Fin c) :
    ((act (ts.map (projectTerm r))).t 0 i j).val =
      ∑ k, (r.t 0 0 k).val * ((act ts).t k i j).val := by
  induction ts with
  | nil => simp [act,Block.zero]
  | cons t ts ih =>
    simp only [List.map_cons,act,Block.plus,val_add,mul_add,sum_add_distrib,ih]
    rw [project_term]

namespace Network
variable (N : Network)

def Projected (rad : ℕ) (x v : Label) (T : N.Vertices x) (U : N.Vertices v) (z k : Label)
    (coeff : Block 1 1 (N.d v z)) : Prop :=
  Check rad (N.dd * N.dd * N.de) 1
    ((N.vertexTerms x v T z k).map (projectTerm coeff)) (project coeff (U z k))

instance (rad : ℕ) (x v : Label) (T : N.Vertices x) (U : N.Vertices v) (z k : Label)
    (coeff : Block 1 1 (N.d v z)) : Decidable (N.Projected rad x v T U z k coeff) := by
  unfold Projected
  infer_instance

theorem projected {rad x v T U z k coeff} (h : N.Projected rad x v T U z k coeff)
    (den denom : ℕ) (i : Fin (N.d v k)) (j : Fin (N.d k z)) :
    ∑ a, ((coeff.t 0 0 a).val / denom) *
      stepTri N.direct N.inverse x v (N.vertex x T den) z k a i j =
    ∑ a, ((coeff.t 0 0 a).val / denom) * N.vertex v U den z k a i j := by
  have e := Check.sound h (Nat.mul_pos (Nat.mul_pos N.dd_pos N.dd_pos) N.de_pos).ne'
    (by decide) 0 i j
  rw [project_act,Nat.cast_one,div_one] at e
  simp only [project,val_total,val_mul,div_eq_mul_inv] at e
  simp only [tri_eq,vertex,div_eq_mul_inv]
  apply Eq.trans _ (congrArg (fun u : ℂ => u * (denom : ℂ)⁻¹ * (den : ℂ)⁻¹) e |>.trans ?_)
  all_goals
    simp only [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    ring

end Network
end CatLib.MoritaClassification.Flat
