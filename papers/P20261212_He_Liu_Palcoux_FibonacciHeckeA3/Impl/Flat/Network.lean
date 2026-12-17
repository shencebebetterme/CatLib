/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.Matrix
public import CatLib.FusionCategory.Connection.Transport

/-! # From block checks to a vertical edge

Each trivalent block has an output leg and two input legs. The cap
uses an identity in place of the output leg. Blocks of zero width or
with a zero input crossing can be removed before evaluation.
-/

@[expose] public section
namespace CatLib.MoritaClassification.Flat
open AlgebraX5 AlgebraX5.Quad CatLib.Connection
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

abbrev Label := Fin 28

variable {a b c : ℕ}

def collect (f : Label → List (Term a b c)) : List (Term a b c) :=
  (List.ofFn f).flatten

theorem act_append (s t : List (Term a b c)) (i j k) :
    ((act (s ++ t)).t i j k).val = ((act s).t i j k).val + ((act t).t i j k).val := by
  induction s with
  | nil => simp [act,Block.zero]
  | cons x xs ih => simp only [List.cons_append,act,Block.plus,val_add,ih,add_assoc]

theorem act_collect (f : Label → List (Term a b c)) (i j k) :
    ((act (collect f)).t i j k).val = ∑ y, ((act (f y)).t i j k).val := by
  let g (l : List (Term a b c)) := ((act l).t i j k).val
  have h (l : List (List (Term a b c))) : g l.flatten = (l.map g).sum := by
    induction l with
    | nil => simp [g,act,Block.zero]
    | cons x xs ih =>
      rw [List.flatten_cons,show g (x ++ xs.flatten) = g x + g xs.flatten from act_append _ _ _ _ _,
        ih,List.map_cons,List.sum_cons]
  simpa only [List.map_ofFn,Fin.sum_ofFn,Function.comp_def,g,collect] using h (List.ofFn f)

theorem zero_of_limit (x : Block a b c) (h : x.limit = 0) (i j k) :
    (x.t i j k).val = 0 := by
  have f : x.t i j k = scalar 0 := by
    apply coord_inj
    intro t
    have q := x.bound i j k t
    rw [h,Nat.cast_zero,abs_nonpos_iff] at q
    rw [q]
    fin_cases t <;> rfl
  simp [f]

def single (t : Term a b c) : List (Term a b c) :=
  if t.n = 0 ∨ t.m = 0 ∨ t.l = 0 ∨ t.D.x.limit = 0 ∨ t.D.y.limit = 0 ∨
    t.D.z.limit = 0 ∨ t.source.limit = 0 then [] else [t]

theorem act_single (t : Term a b c) (i j k) :
    ((act (single t)).t i j k).val = ((t.D.act t.source).t i j k).val := by
  unfold single
  split
  · next h =>
    rw [zero_of_limit (t.D.act t.source) (by
      change t.l * (6*t.D.z.limit * (t.m * (6*t.D.y.limit * (t.n *
        (6*t.D.x.limit * t.source.limit))))) = 0
      rcases h with h|h|h|h|h|h|h <;> simp [h])]
    simp [act,Block.zero]
  · simp [act,Block.zero,Block.plus]

structure Network where
  d : Label → Label → ℕ
  D : ∀ x j v k, Mat (d x j) (d v k)
  E : ∀ x j v k, Mat (d v k) (d x j)
  dd : ℕ
  de : ℕ
  hd : ∀ x j v k, (D x j v k).den = dd
  he : ∀ x j v k, (E x j v k).den = de

namespace Network
variable (N : Network)

abbrev Vertices (x : Label) := ∀ y j, Block (N.d x y) (N.d x j) (N.d j y)
abbrev Caps (x : Label) := ∀ j, Block 1 (N.d x j) (N.d j x)

noncomputable def direct : Direct ℂ N.d := fun x j v k => (N.D x j v k).val
noncomputable def inverse : Inverse ℂ N.d := fun x j v k => (N.E x j v k).val

theorem dd_pos : 0 < N.dd := N.hd 0 0 0 0 ▸ (N.D 0 0 0 0).pos
theorem de_pos : 0 < N.de := N.he 0 0 0 0 ▸ (N.E 0 0 0 0).pos

def vertexTerms (x v : Label) (T : N.Vertices x) (z k : Label) :
    List (Term (N.d v z) (N.d v k) (N.d k z)) :=
  collect fun y => collect fun j =>
    single ⟨N.d x y,N.d x j,N.d j y,
      ⟨(N.E x y v z).left,(N.D x j v k).right,(N.D j y k z).right⟩,T y j⟩

def capTerms (x v : Label) (K : N.Caps x) (k : Label) :
    List (Term 1 (N.d v k) (N.d k v)) :=
  collect fun j =>
    single ⟨1,N.d x j,N.d j x,⟨identity,(N.D x j v k).right,(N.D j x k v).right⟩,K j⟩

noncomputable def vertex (x : Label) (T : N.Vertices x) (den : ℕ) : Tri ℂ N.d x :=
  fun y j u t w => ((T y j).t u t w).val / den

noncomputable def cap (x : Label) (K : N.Caps x) (den : ℕ) : Cap ℂ N.d x :=
  fun j t w => ((K j).t 0 t w).val / den

theorem tri_eq (x v : Label) (T : N.Vertices x) (den : ℕ) (z k a b c) :
    stepTri N.direct N.inverse x v (N.vertex x T den) z k a b c =
      ((act (N.vertexTerms x v T z k)).t a b c).val / (N.dd * N.dd * N.de : ℕ) / den := by
  simp only [stepTri,vertexTerms,vertex,direct,inverse,act_collect,act_single,Legs.act,
    val_total,val_mul,Mat.val,Matrix.of_apply,N.hd,N.he,Mat.left,Mat.right,div_eq_mul_inv,
    Nat.cast_mul,Finset.mul_sum,Finset.sum_mul]
  iterate 5 apply Finset.sum_congr rfl; intro _ _
  ring

theorem cap_eq (x v : Label) (K : N.Caps x) (den : ℕ) (k b c) :
    stepCap N.direct x v (N.cap x K den) k b c =
      ((act (N.capTerms x v K k)).t 0 b c).val / (N.dd * N.dd : ℕ) / den := by
  simp only [stepCap,capTerms,cap,direct,act_collect,act_single,Legs.act,
    val_total,val_mul,Mat.val,Matrix.of_apply,N.hd,Mat.right,identity,Fin.sum_univ_one,
    val_scalar,Nat.cast_one,one_mul,div_eq_mul_inv,Nat.cast_mul,Finset.mul_sum,Finset.sum_mul]
  iterate 3 apply Finset.sum_congr rfl; intro _ _
  ring

def TestTri (r : ℕ) (x v : Label) (T : N.Vertices x) (U : N.Vertices v) (z k : Label) : Prop :=
  Check r (N.dd * N.dd * N.de) 1 (N.vertexTerms x v T z k) (U z k)

def TestCap (r : ℕ) (x v : Label) (K : N.Caps x) (L : N.Caps v) (k : Label) : Prop :=
  Check r (N.dd * N.dd) 1 (N.capTerms x v K k) (L k)

instance (r : ℕ) (x v : Label) (T : N.Vertices x) (U : N.Vertices v) (z k : Label) :
    Decidable (N.TestTri r x v T U z k) := by unfold TestTri; infer_instance

instance (r : ℕ) (x v : Label) (K : N.Caps x) (L : N.Caps v) (k : Label) :
    Decidable (N.TestCap r x v K L k) := by unfold TestCap; infer_instance

theorem tri_checked {r x v T U z k} (h : N.TestTri r x v T U z k) (den : ℕ) (a b c) :
    stepTri N.direct N.inverse x v (N.vertex x T den) z k a b c =
      N.vertex v U den z k a b c := by
  rw [tri_eq,Check.sound h (Nat.mul_pos (Nat.mul_pos N.dd_pos N.dd_pos) N.de_pos).ne'
    (by decide) a b c,Nat.cast_one,div_one]
  rfl

theorem cap_checked {r x v K L k} (h : N.TestCap r x v K L k) (den : ℕ) (b c) :
    stepCap N.direct x v (N.cap x K den) k b c = N.cap v L den k b c := by
  rw [cap_eq,Check.sound h (Nat.mul_pos N.dd_pos N.dd_pos).ne' (by decide) 0 b c,
    Nat.cast_one,div_one]
  rfl

end Network
end CatLib.MoritaClassification.Flat
