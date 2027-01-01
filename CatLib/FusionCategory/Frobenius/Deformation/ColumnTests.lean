/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:04:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.UniformColumns

/-! # Linear tests for bounded families of Hecke columns
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {V I X Y Z R : Type} [Field R]
    {m : V → ℕ} {U : V → Prop} {P : X → Prop} {Q : Y → Prop} {S : Z → Prop}

/-- A linear functional depending only on values on the indicated set. -/
structure Probe (R X : Type) [Field R] (P : X → Prop) where
  eval : (X → R) →ₗ[R] R
  congr : ∀ {f g : X → R}, (∀ x, P x → f x = g x) → eval f = eval g

namespace Probe

def point (x : X) (a : P x) : Probe R X P where
  eval := LinearMap.proj x
  congr h := h x a

def rows (A : I → X → R) (T : V → (X → R) → X → R) (p : Probe R X P)
    (v : V) (i : I) : R := p.eval (T v (A i))

def Detects (m : V → ℕ) (U : V → Prop) (A : I → X → R)
    (T : V → (X → R) → X → R) (p : Probe R X P) : Prop :=
  (∃ i, p.eval (A i) ≠ 0) ∧ ColumnBound m U (p.rows A T)

/-- A matrix of tests on `X`, indexed by two smaller spaces. -/
abbrev MatrixOf (R X Y Z : Type) [Field R] (P : X → Prop) := Y → Z → Probe R X P

def slice (B : MatrixOf R X Y Z P) (A : I → X → R)
    (w : I × Subtype S) (y : Y) : R := (B y w.2.val).eval (A w.1)

def contract (B : MatrixOf R X Y Z P) (p : Probe R Y Q)
    (f : X → R) (z : Z) : R := p.eval (fun y => (B y z).eval f)

def pair (B : MatrixOf R X Y Z P) (p : Probe R Y Q) (q : Probe R Z S) :
    Probe R X P where
  eval := {
    toFun f := q.eval (contract B p f)
    map_add' f g := by
      rw [← map_add]
      apply congrArg q.eval
      ext z
      unfold contract
      rw [Pi.add_apply,← map_add]
      exact congrArg p.eval (funext fun y => map_add _ _ _)
    map_smul' a f := by
      rw [RingHom.id_apply,← map_smul]
      apply congrArg q.eval
      ext z
      change p.eval _ = a • p.eval _
      rw [← map_smul]
      exact congrArg p.eval (funext fun y => map_smul _ _ _) }
  congr h := q.congr fun z _ => p.congr fun y _ => (B y z).congr h

theorem commutes_sum (p : Probe R Y Q) (W : (Z → R) → Z → R) {z : Z}
    (h : ∃ (D : Type) (_ : Fintype D) (a : D → Z), ∀ f, W f z = ∑ i, f (a i))
    (M : Y → Z → R) :
    p.eval (fun y => W (M y) z) = W (fun s => p.eval fun y => M y s) z := by
  obtain ⟨D,_,a,t⟩ := h
  rw [t,← map_sum]
  exact congrArg p.eval (funext fun y => by rw [Finset.sum_apply,t])

theorem detects_pair (B : MatrixOf R X Y Z P) (A : I → X → R)
    (p : Probe R Y Q) (q : Probe R Z S)
    {T : V → (X → R) → X → R} {H : V → (Y → R) → Y → R}
    {W : V → (Z → R) → Z → R} {c : ℕ → R}
    (a : p.Detects m U (slice (S := S) B A) H)
    (b : q.Detects m U (contract B p ∘ A) W)
    (h : ∀ v, U v → ∀ z, S z →
      ∃ (D : Type) (_ : Fintype D) (w : D → Z), ∀ f, W v f z = ∑ i, f (w i))
    (formula : ∀ v, U v → ∀ i y z, Q y → S z →
      (B y z).eval (T v (A i)) =
        c (m v) * H v (fun x => (B x z).eval (A i)) y +
          W v (fun w => (B y w).eval (A i)) z) :
    (pair B p q).Detects m U A T := by
  refine ⟨b.1,?_⟩
  let lift (f : I × Subtype S → R) (i : I) (z : Z) :=
    if e : S z then f (i,⟨z,e⟩) else 0
  apply a.2.combine b.2 fun n x y i => c n * q.eval (lift x i) + y i
  intro v hv
  funext i
  change q.eval (contract B p (T v (A i))) =
    c (m v) * q.eval (lift _ i) + q.eval (W v (contract B p (A i)))
  rw [← smul_eq_mul,← map_smul,← map_add]
  apply q.congr
  intro z hz
  rw [Pi.add_apply,Pi.smul_apply,show lift _ i z = _ from dite_eq_left hz]
  let M (y : Y) (z : Z) := (B y z).eval (A i)
  change p.eval _ = c (m v) • p.eval (H v (fun y => M y z)) +
    W v (fun s => p.eval fun y => M y s) z
  rw [← commutes_sum p (W v) (h v hv z hz) M,← map_smul,← map_add]
  exact p.congr fun y hy => formula v hv i y z hy hz

end Probe

end CatLib.Frobenius.Deformation
