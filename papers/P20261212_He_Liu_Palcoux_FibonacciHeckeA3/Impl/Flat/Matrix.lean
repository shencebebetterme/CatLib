/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.Storage

/-! # Matrix products in the path bases of a connection

Row and column coordinates are evaluated at independent radix strides.
The tests compare two products, a triple product with its proposed value,
or a product with the identity. Their conclusions concern complex matrices.
-/

@[expose] public section
namespace CatLib.MoritaClassification.Flat
open AlgebraX5 AlgebraX5.Quad
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

structure Mat (a b : ℕ) where
  data : Block a b 1
  den : ℕ
  pos : 0 < den

namespace Mat

variable {a b c n m : ℕ}

def read (den bits : ℕ) (columns : Fin b → Column) (pos : 0 < den := by decide) : Mat a b :=
  ⟨Flat.read bits (fun _ => columns),den,pos⟩

def zero : Mat a b := ⟨Block.zero,1,by decide⟩

def eye (a : ℕ) : Mat a a := ⟨⟨fun i j _ => scalar (if i = j then 1 else 0),1,by
  intro i j _ t
  split <;> fin_cases t <;> decide⟩,1,by decide⟩

noncomputable def val (X : Mat a b) : Matrix (Fin a) (Fin b) ℂ :=
  Matrix.of fun i j => (X.data.t i j 0).val / X.den

@[simp] theorem val_eye : (eye a).val = 1 := by
  ext i j
  simp [val,eye,Matrix.one_apply]

theorem ne (X : Mat a b) : (X.den : ℂ) ≠ 0 := by exact_mod_cast X.pos.ne'

def prod (X : Mat a n) (Y : Mat n b) : Mat a b where
  data := ⟨fun i j _ => total n fun k => (X.data.t i k 0).mul (Y.data.t k j 0),
    n*(6*X.data.limit*Y.data.limit),fun i j _ =>
      Bound.total fun k => (X.data.bound i k 0).mul (Y.data.bound k j 0)⟩
  den := X.den * Y.den
  pos := Nat.mul_pos X.pos Y.pos

theorem val_prod (X : Mat a n) (Y : Mat n b) :
    (X.prod Y).val = X.val * Y.val := by
  ext i j
  simp only [val,Matrix.mul_apply,Matrix.of_apply,prod,val_total,val_mul,
    Nat.cast_mul,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

def eval (r : ℕ) (X : Mat a n) (Y : Mat n b) : Quad :=
  total n fun k => (horner r a (fun i => X.data.t i k 0)).mul
    (horner (r^a) b (fun j => Y.data.t k j 0))

theorem val_eval (r : ℕ) (X : Mat a n) (Y : Mat n b) :
    (eval r X Y).val = ((X.prod Y).data.encode r).val := by
  simp only [eval,prod,Block.encode,val_horner,val_total,val_mul,Nat.cast_pow,
    Fin.sum_univ_one,Fin.val_zero,pow_zero,one_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

def radix (X Y : Mat a b) := X.den * Y.data.limit + Y.den * X.data.limit + 1

theorem test {X Y : Mat a b} {x y : Quad} (f : x.val = (X.data.encode (radix X Y)).val)
    (g : y.val = (Y.data.encode (radix X Y)).val)
    (e : scale Y.den x = scale X.den y) : X.val = Y.val := by
  have a' := congrArg Quad.val e
  rw [val_scale,val_scale,f,g,← Block.val_times,← Block.val_times,
    Block.val_encode,Block.val_encode] at a'
  have eq := pack_inj (X.data.times Y.den).bound (Y.data.times X.den).bound
    (b := radix X Y) (by simp only [Block.times,radix]; omega) a'
  ext i j
  have h := congrArg (fun t => (t i j 0).val) eq
  simp only [Block.times,val_scale] at h
  simp only [val,Matrix.of_apply]
  rw [div_eq_div_iff X.ne Y.ne,mul_comm,mul_comm _ (X.den : ℂ)]
  exact h

def pair (X : Mat a n) (Y : Mat n b) (Z : Mat a m) (T : Mat m b) : Prop :=
  let r := radix (X.prod Y) (Z.prod T)
  scale (Z.den*T.den) (eval r X Y) = scale (X.den*Y.den) (eval r Z T)

instance (X : Mat a n) (Y : Mat n b) (Z : Mat a m) (T : Mat m b) :
    Decidable (pair X Y Z T) := by unfold pair; infer_instance

theorem pair.sound {X : Mat a n} {Y : Mat n b} {Z : Mat a m} {T : Mat m b}
    (h : pair X Y Z T) : X.val * Y.val = Z.val * T.val := by
  rw [← val_prod,← val_prod]
  exact test (val_eval _ X Y) (val_eval _ Z T) h

def equals (X : Mat a n) (Y : Mat n b) (Z : Mat a b) : Prop :=
  let r := radix (X.prod Y) Z
  scale Z.den (eval r X Y) = scale (X.den*Y.den) (Z.data.encode r)

instance (X : Mat a n) (Y : Mat n b) (Z : Mat a b) :
    Decidable (equals X Y Z) := by unfold equals; infer_instance

theorem equals.sound {X : Mat a n} {Y : Mat n b} {Z : Mat a b}
    (h : equals X Y Z) : X.val * Y.val = Z.val := by
  rw [← val_prod]
  exact test (val_eval _ X Y) rfl h

abbrev inverse (X : Mat a n) (Y : Mat n a) := equals X Y (eye a)

theorem inverse.sound {X : Mat a n} {Y : Mat n a}
    (h : inverse X Y) : X.val * Y.val = 1 :=
  (equals.sound h).trans val_eye

def left (X : Mat a n) : Block a 1 n :=
  ⟨fun i _ j => X.data.t i j 0,X.data.limit,fun i _ j => X.data.bound i j 0⟩

def right (Z : Mat m b) : Block b 1 m :=
  ⟨fun j _ i => Z.data.t i j 0,Z.data.limit,fun j _ i => Z.data.bound i j 0⟩

def term (X : Mat a n) (Y : Mat n m) (Z : Mat m b) : Term a b 1 :=
  ⟨n,m,1,⟨X.left,Z.right,identity⟩,Y.data⟩

def triple (X : Mat a n) (Y : Mat n m) (Z : Mat m b) (T : Mat a b) : Prop :=
  let ts := [term X Y Z]
  let d := X.den * Y.den * Z.den
  Check (T.den * (act ts).limit + d * T.data.limit + 1) d T.den ts T.data

instance (X : Mat a n) (Y : Mat n m) (Z : Mat m b) (T : Mat a b) :
    Decidable (triple X Y Z T) := by unfold triple; infer_instance

theorem triple.sound {X : Mat a n} {Y : Mat n m} {Z : Mat m b} {T : Mat a b}
    (h : triple X Y Z T) : X.val * Y.val * Z.val = T.val := by
  unfold triple at h
  ext i j
  refine Eq.trans ?_ (Check.sound h
    (Nat.mul_pos (Nat.mul_pos X.pos Y.pos) Z.pos).ne' T.pos.ne' i j 0)
  simp only [act,Block.plus,Block.zero,term,Legs.act,left,right,identity,val_add,val_scalar,
    val_mul,val_total,Nat.cast_one,Nat.cast_zero,Fin.sum_univ_one,add_zero,one_mul,
    Matrix.mul_apply,val,Matrix.of_apply,Finset.mul_sum,Finset.sum_mul,
    Nat.cast_mul,div_eq_mul_inv]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

end Mat
end CatLib.MoritaClassification.Flat
