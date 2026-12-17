/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:11:16 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.Annulus

/-! # The finite arithmetic data for recovering the two-strand operator

The entries of H give one gauge for each crossing matrix. The reconstruction
does not require a choice of bases on the individual paths.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalFour

def external (a : Target) : Prop := a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 8
def paired (a : Target) : Prop := a = 1 ∨ a = 4
instance (a : Target) : Decidable (external a) := by unfold external; infer_instance
instance (a : Target) : Decidable (paired a) := by unfold paired; infer_instance

def ratio (a : Target) (i j : Path) := b i * b j / u a
def den (a : Target) (i j : Path) := 1 - q^2 * ratio a i j
def f (a : Target) (i j : Path) := (den a i j)⁻¹
def g (a : Target) (i : Path) := (q^2 - 1) * f a i i

structure Arithmetic (p : Target → Path → ℂ) (w r : Path → ℂ)
    (H : Target → Matrix Path Path ℂ) : Prop where
  inj : Function.Injective b
  mu : skein e1 ≠ 0
  denom : ∀ a i j, active a i → active a j → (¬ paired a ∨ i = j) → den a i j ≠ 0
  off : ∀ a i, external a → active a i → g a i * (ratio a i i * g a i) ≠ 1
  pad : ∀ a i, ¬ active a i → p a i = 0
  absent : ∀ a i, paired a → p a i = 0
  cauchy : ∀ a i, external a → active a i →
    ∑ j, f a i j * (skein e1 * p a j) = e1 - g a i
  vacuum : ∀ i, D 6 * w i * D 1 = D (pathTarget i)
  trace : ∀ i, ∑ a, D a * p a i = D (pathTarget i)
  rne : ∀ i, r i ≠ 0
  square : ∀ i j, p 6 i * w j * r j ^ 2 = p 6 j * w i * r i ^ 2
  signs : ∀ ε : Path → Bool, (∑ j, (if ε j then 1 else -1 : ℂ) * r j * w j) = 0 →
    ∀ i j, ε i = ε j
  support : ∀ a, supported a (H a)
  ordinary : ∀ a i j, external a → active a i → active a j →
    H a i j = (if i = j then g a i else 0) + f a i j * (skein e1 * p a j)
  returning : ∀ i j, H 6 i j = (if i = j then g 6 i else 0) +
    f 6 i j * (skein e0 * w j + skein e1 * (r i * p 6 j / r j))
  pair_diag : ∀ a i, paired a → active a i → H a i i = g a i
  pair_ne : ∀ a i j, paired a → active a i → active a j → i ≠ j → H a i j ≠ 0
  pair_inv : ∀ a i, paired a → active a i →
    ∑ k, H a i k * (ratio a k i * H a k i) = 1

def SpinCheck (H : Target → Matrix Path Path ℂ) (spin : Path → Matrix (Fin 2) (Fin 2) ℂ) :=
  ∀ a i j l t, active a i → active a j →
    ∑ k, ((spin i * spin k) l t + (spin k * spin j) l t) *
      (H a i k * (ratio a k j * H a k j)) = 0

end CatLib.WZW.ExceptionalFour
