/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Hecke/Tower, Hecke/Tower.
-/
module

public import CatLib.BraidGroup.Hecke.Basic
public import Mathlib.Algebra.Colimit.DirectLimit

@[expose] public section

namespace CatLib

/-!
# The tower of type A Hecke algebras and its inductive limit

`HeckeAlgebra.incl` is the standard map `H_m → H_n` for `m ≤ n`, which sends each generator to
the generator with the same index; `HeckeAlgebra.Limit` is the direct limit of the resulting
directed system of algebras, with canonical maps `HeckeAlgebra.toLimit`.
-/

namespace HeckeAlgebra

variable {R : Type*} [CommRing R] (a b : R) {n : ℕ}

/-- The universal property of the presentation: elements `f i` of an `R`-algebra that satisfy
the defining relations determine an algebra map out of the Hecke algebra. -/
def lift {A : Type*} [Semiring A] [Algebra R A] (f : Fin (n - 1) → A)
    (hq : ∀ i, f i * f i = a • f i + algebraMap R A b)
    (hb : ∀ i j : Fin (n - 1), j.val = Nat.succ i.val → f i * f j * f i = f j * f i * f j)
    (hc : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i) :
    HeckeAlgebra R a b n →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, by
    rintro x y (⟨i, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩)
    · simp [hq i]
    · simp [hb i j h]
    · simp [hc i j h]⟩

/-- The map given by the universal property sends each generator where it was told to. -/
theorem lift_T {A : Type*} [Semiring A] [Algebra R A] (f : Fin (n - 1) → A) (hq) (hb) (hc)
    (i : Fin (n - 1)) : lift a b f hq hb hc (T a b i) = f i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply f i)

/-- The standard map from the Hecke algebra on `m` strands to the one on `n ≥ m` strands: the
algebra map sending the generator `T i` to the generator `T i` with the same index.

Convention: defined for all `m ≤ n`, where the source names the one-step inclusions; for `m ≤ 1` the algebra on `m` strands is the ground ring, with no generator, and the map is the structure map of the algebra on `n` strands.

See more: birman-brendle-braids-survey p.48 -/
def incl {m n : ℕ} (h : m ≤ n) : HeckeAlgebra R a b m →ₐ[R] HeckeAlgebra R a b n :=
  lift a b (fun i => T a b (Fin.castLE (Nat.sub_le_sub_right h 1) i))
    (fun _ => T_mul_self a b _)
    (fun _ _ hij => T_braid a b _ _ hij)
    (fun _ _ hij => T_comm a b _ _ hij)

instance instDirectedSystem :
    DirectedSystem (HeckeAlgebra R a b) (fun _ _ h => ⇑(incl a b h)) where
  map_self n x := by
    have : incl a b (le_refl n) = AlgHom.id R _ :=
      algHom_ext a b fun i => by simp [incl, lift_T]
    rw [this]
    rfl
  map_map k j i hij hjk x := by
    have : (incl a b hjk).comp (incl a b hij) = incl a b (hij.trans hjk) :=
      algHom_ext a b fun i => by simp [incl, lift_T]
    exact congrArg (fun f => f x) this

/-- Abbreviation for the inductive limit of the tower of Hecke algebras along the standard maps
`HeckeAlgebra.incl`: Mathlib's direct limit of this directed system of algebras, a ring and an
`R`-algebra.  The tower is indexed from `n = 0`; the algebras on zero and on one strand have no
generators, so starting the tower at one strand gives the same limit. -/
abbrev Limit (R : Type*) [CommRing R] (a b : R) : Type _ :=
  DirectLimit (HeckeAlgebra R a b) (fun _ _ h => incl a b h)

/-- The canonical algebra map from the Hecke algebra on `n` strands to the inductive limit of
the tower: Mathlib's `DirectLimit.Algebra.of` for this directed system. -/
noncomputable def toLimit (n : ℕ) : HeckeAlgebra R a b n →ₐ[R] Limit R a b :=
  DirectLimit.Algebra.of (HeckeAlgebra R a b) (fun _ _ h => incl a b h) n

end HeckeAlgebra

/-!
# Lemmas on the tower of Hecke algebras and its limit

Values of the tower maps on generators, functoriality, compatibility with the canonical maps to
the limit, and the ways to reach every element of the limit from a finite stage.
-/

namespace HeckeAlgebra

variable {R : Type*} [CommRing R] (a b : R)

/-- The tower map sends a generator to the generator with the same index. -/
theorem incl_T {m n : ℕ} (h : m ≤ n) (i : Fin (m - 1)) :
    incl a b h (T a b i) = T a b (Fin.castLE (Nat.sub_le_sub_right h 1) i) :=
  lift_T a b _ _ _ _ i

/-- The tower map from an algebra to itself is the identity. -/
theorem incl_refl (n : ℕ) : incl a b (le_refl n) = AlgHom.id R (HeckeAlgebra R a b n) :=
  algHom_ext a b fun i => by simp [incl_T]

/-- The tower map from an algebra to itself fixes every element. -/
theorem incl_refl_apply (n : ℕ) (x : HeckeAlgebra R a b n) : incl a b (le_refl n) x = x := by
  rw [incl_refl]
  rfl

/-- Tower maps compose. -/
theorem incl_comp {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n) :
    (incl a b h').comp (incl a b h) = incl a b (h.trans h') :=
  algHom_ext a b fun i => by simp [incl_T]

/-- Tower maps compose, applied to an element. -/
theorem incl_incl {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n) (x : HeckeAlgebra R a b l) :
    incl a b h' (incl a b h x) = incl a b (h.trans h') x :=
  congrArg (fun f => f x) (incl_comp a b h h')

/-- The canonical maps to the limit are compatible with the tower maps. -/
theorem toLimit_incl {m n : ℕ} (h : m ≤ n) (x : HeckeAlgebra R a b m) :
    toLimit a b n (incl a b h x) = toLimit a b m x :=
  DirectLimit.Algebra.of_f (f := fun _ _ h => incl a b h) h x

/-- Every element of the limit comes from a finite stage of the tower. -/
theorem exists_toLimit_eq (y : Limit R a b) :
    ∃ (n : ℕ) (x : HeckeAlgebra R a b n), toLimit a b n x = y := by
  induction y using DirectLimit.induction with
  | ih n x => exact ⟨n, x, rfl⟩

/-- Two elements of the limit come from a common finite stage of the tower. -/
theorem exists_toLimit_eq₂ (y z : Limit R a b) :
    ∃ (n : ℕ) (x x' : HeckeAlgebra R a b n), toLimit a b n x = y ∧ toLimit a b n x' = z := by
  obtain ⟨m, x, rfl⟩ := exists_toLimit_eq a b y
  obtain ⟨m', x', rfl⟩ := exists_toLimit_eq a b z
  exact ⟨max m m', incl a b (le_max_left m m') x, incl a b (le_max_right m m') x',
    toLimit_incl a b _ x, toLimit_incl a b _ x'⟩

/-- Two elements of finite stages have the same image in the limit exactly when they agree at
some later stage. -/
theorem toLimit_eq_iff {m n : ℕ} (x : HeckeAlgebra R a b m) (y : HeckeAlgebra R a b n) :
    toLimit a b m x = toLimit a b n y ↔
      ∃ (l : ℕ) (hm : m ≤ l) (hn : n ≤ l), incl a b hm x = incl a b hn y :=
  Quotient.eq

/-- A family of linear maps on the stages of the tower that is compatible with the successive
tower maps is compatible with all of them. -/
theorem compatible_of_succ {P : Type*} [AddCommGroup P] [Module R P]
    (g : ∀ n, HeckeAlgebra R a b n →ₗ[R] P)
    (hg : ∀ n x, g (n + 1) (incl a b (Nat.le_succ n) x) = g n x)
    {m n : ℕ} (h : m ≤ n) (x : HeckeAlgebra R a b m) : g n (incl a b h x) = g m x := by
  induction n, h using Nat.le_induction with
  | base => rw [incl_refl_apply]
  | succ n hmn ih =>
    rw [← incl_incl a b hmn (Nat.le_succ n), hg, ih]

/-- The linear map on the limit induced by a family of linear maps on the stages of the tower
that is compatible with the successive tower maps. -/
noncomputable def Limit.liftLinear {P : Type*} [AddCommGroup P] [Module R P]
    (g : ∀ n, HeckeAlgebra R a b n →ₗ[R] P)
    (hg : ∀ n x, g (n + 1) (incl a b (Nat.le_succ n) x) = g n x) : Limit R a b →ₗ[R] P :=
  DirectLimit.Module.lift R ℕ (HeckeAlgebra R a b) (fun _ _ h => incl a b h) g
    (fun _ _ h x => compatible_of_succ a b g hg h x)

/-- The induced linear map on the limit restricts to the given maps on the stages. -/
theorem Limit.liftLinear_toLimit {P : Type*} [AddCommGroup P] [Module R P]
    (g : ∀ n, HeckeAlgebra R a b n →ₗ[R] P)
    (hg : ∀ n x, g (n + 1) (incl a b (Nat.le_succ n) x) = g n x) (n : ℕ)
    (x : HeckeAlgebra R a b n) : Limit.liftLinear a b g hg (toLimit a b n x) = g n x :=
  rfl

end HeckeAlgebra

end CatLib
