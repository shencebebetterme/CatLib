/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:07:04 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! # Cobar cochains for a coaugmented endofunctor

For `η : 𝟭 C ⟶ T`, insert `η` in all positions with alternating signs.
The differential on `Tⁿ X` satisfies `d₀ = η_X` and `dₙ₊₁ = η − T(dₙ)`.
Naturality of `η` proves `d² = 0`. A natural retraction after applying
a functor `U` contracts the augmented complex after applying `U`.
No multiplication on `T` is used.

See Faitg, Gainutdinov and Schweigert, *Davydov–Yetter cohomology
and relative homological algebra*, §2, for the relative resolution method.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cobar
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] (T : C ⥤ C) (X : C)

/-- Term `Tⁿ X` of the augmented cobar construction. -/
abbrev term : ℕ → C := Nat.rec X (fun _ Y => T.obj Y)

variable {T} (η : 𝟭 C ⟶ T) [Preadditive C]

/-- The alternating sum of insertions of `η` in `Tⁿ X`. -/
def d : (n : ℕ) → term T X n ⟶ term T X (n+1)
  | 0 => η.app X
  | n+1 =>
    (show T.obj (term T X n) ⟶ T.obj (term T X (n+1)) from η.app (T.obj (term T X n))) - T.map (d n)

@[simp] theorem d_zero : d X η 0 = η.app X := rfl

theorem d_succ (n : ℕ) : d X η (n+1) =
    (show T.obj (term T X n) ⟶ T.obj (term T X (n+1)) from η.app (T.obj (term T X n))) - T.map (d X η n) := rfl

section Square
variable [T.Additive]

/-- Successive insertions cancel in pairs, including at the augmentation. -/
@[reassoc (attr := simp)] theorem d_comp_d (n : ℕ) : d X η n ≫ d X η (n+1) = 0 := by
  induction n with
  | zero =>
    rw [d_succ, Preadditive.comp_sub, sub_eq_zero]
    exact η.naturality (η.app X)
  | succ n ih =>
    rw [d_succ X η (n+1), Preadditive.comp_sub, sub_eq_zero]
    have eq : d X η (n+1) ≫ η.app (term T X (n+2)) =
        η.app (term T X (n+1)) ≫ T.map (d X η (n+1)) := η.naturality _
    rw [eq]
    conv_rhs => lhs; rw [d_succ]
    rw [Preadditive.sub_comp, ← T.map_comp, ih, T.map_zero, sub_zero]

end Square

variable {D : Type*} [Category* D] [Preadditive D] (U : C ⥤ D) [U.Additive]

/-- A splitting of the coaugmentation after applying `U`.
The naturality of `r` is needed only on arrows coming from `C`. -/
structure Splitting where
  r : T ⋙ U ⟶ U
  retract (Y : C) : U.map (η.app Y) ≫ r.app Y = 𝟙 (U.obj Y)

variable {X η U}

/-- The retraction of the outermost insertion contracts the entire augmented
complex. At `Tⁿ⁺¹ X` this reads `hₙ dₙ + dₙ₊₁ hₙ₊₁ = 𝟙`. -/
theorem Splitting.contract (s : Splitting η U) (X : C) (n : ℕ) :
    (s.r.app (term T X n) ≫ U.map (d X η n) : U.obj (term T X (n+1)) ⟶ _) +
      (U.map (d X η (n+1)) ≫ s.r.app (term T X (n+1))) = 𝟙 (U.obj (term T X (n+1))) := by
  have nat : U.map (T.map (d X η n)) ≫ s.r.app (term T X (n+1)) =
      s.r.app (term T X n) ≫ U.map (d X η n) := s.r.naturality _
  rw [d_succ, U.map_sub, Preadditive.sub_comp, s.retract, nat, add_sub_cancel]

/-- An actual natural retraction `r : T ⟶ 𝟭 C` gives a splitting over the identity. -/
def splitId (r : T ⟶ 𝟭 C) (h : ∀ Y, η.app Y ≫ r.app Y = 𝟙 Y) :
    Splitting η (𝟭 C) where
  r := r
  retract := h

section Cohomology
variable (k : Type*) [CommRing k] [Linear k C] (P X : C) (η : 𝟭 C ⟶ T) [T.Additive]

/-- The coefficients in degree `n` are arrows `P ⟶ Tⁿ⁺¹ X`. -/
abbrev Cochains (n : ℕ) := P ⟶ term T X (n+1)

/-- The degree `n` differential is postcomposition with `dₙ₊₁`. -/
def differential (n : ℕ) :
    ModuleCat.of k (Cochains (T := T) P X n) ⟶ ModuleCat.of k (Cochains (T := T) P X (n+1)) :=
  ModuleCat.ofHom (Linear.rightComp k P (d X η (n+1)))

/-- Apply `Hom(P,−)` to the unaugmented cobar complex of `X`. -/
def complex : CochainComplex (ModuleCat k) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of k (Cochains (T := T) P X n))
    (differential k P X η) (fun n => by
      ext f
      change (f ≫ d X η (n+1)) ≫ d X η (n+2) = 0
      rw [Category.assoc, d_comp_d, comp_zero])

/-- The cohomology module `Hⁿ Hom(P,T⁺ X)`. -/
abbrev cohomology (n : ℕ) := (complex k P X η).homology n

variable {P X η}

omit [T.Additive] in
/-- A splitting explicitly integrates each closed cochain of positive degree. -/
theorem Splitting.primitive (s : Splitting η (𝟭 C)) (n : ℕ)
    (f : P ⟶ term T X (n+1)) (hf : f ≫ d X η (n+1) = 0) :
    (f ≫ s.r.app (term T X n)) ≫ d X η n = f := by
  have e := s.contract X n
  simp only [Functor.id_map, Functor.id_obj] at e
  have h := congrArg (f ≫ ·) e
  rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hf, zero_comp,
    add_zero, Category.comp_id] at h
  exact h

/-- If the point splits naturally, then `Hⁿ = 0` in all positive degrees. -/
theorem Splitting.isZero_cohomology (s : Splitting η (𝟭 C)) (P X : C) (n : ℕ) :
    IsZero (cohomology k P X η (n+1)) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  apply ((complex k P X η).exactAt_iff' (i := n) (j := n+1) (k := n+2) (by simp) (by simp)).mpr
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro f hf
  change ((complex k P X η).d (n+1) (n+1+1)) f = 0 at hf
  refine ⟨f ≫ s.r.app (term T X (n+1)), ?_⟩
  change ((complex k P X η).d n (n+1)) (f ≫ s.r.app (term T X (n+1))) = f
  simp only [complex, CochainComplex.of, CochainComplex.of_d] at hf ⊢
  exact s.primitive (n+1) f hf

end Cohomology

end CatLib.Cobar
