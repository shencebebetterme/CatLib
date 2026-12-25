/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:13:13 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.AbsoluteFirst
public import CatLib.CategoryTheory.Homological.Relative.AbsoluteYoneda

/-! # Connecting morphisms in ordinary and relative Ext

An allowable presentation by a projective identifies the comparison
one degree higher with the comparison at the kernel. In particular the
degree-two comparison is injective. Its image consists precisely of
the classes whose dimension shift is allowable.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v w
variable {C : Type u} [Category.{v} C] {D : Type*} [Category* D] [Abelian C]
  {U : C ⥤ D} {W W' X X' Y Y' Z Z' : C} {m n : ℕ}
open Bar Augmented
variable {L : D ⥤ C} (a : L ⊣ U) [Preadditive D] [U.Additive] [U.Faithful]
  [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]
  (k : Type*) [CommRing k] [Linear k C] [HasExt.{w} C]
local notation "R" => augmented (Adjunction.counit a)
local notation "res" => resolution a
local notation "H" => fun V N i => CatLib.Bar.relativeExt a V k N i
variable {P : Augmented C} (r : P.Resolves U)
local notation "Coh" => fun V i => HomologicalComplex.homology (P.complex k V) i
open Abelian

namespace AllowableExact
variable {i : X ⟶ Y} {q : Y ⟶ Z} (h : AllowableExact U i q)

/-- The sign in FGS Theorem 2.9 persists after forgetting allowability. -/
theorem absolute_connect (x : H X W n) :
    (res Z).absolute k W (n+1) (h.connect a k W n x) =
      (-1 : ℤ)^n • (h.exact.extClass.comp ((res X).absolute k W n x) (Nat.one_add n)) := by
  rw [h.connect_yoneda, map_zsmul]
  apply congrArg ((-1 : ℤ)^n • ·)
  refine (res Z).absolute_regrade_comp k (Nat.one_add n) _ _ _ rfl ?_
  rw [Resolves.absolute_yoneda, Resolves.absolute_one, h.toExtension_class]

variable [Projective Y]

omit [U.PreservesEpimorphisms] [U.PreservesMonomorphisms] [Preadditive D] [U.Additive]
    [HasExt.{w} C] [Linear k C] [Abelian C] in
private theorem relative : IsProjectiveRelativeTo U Y := by
  intro P Q j hj f
  have : Epi j := U.epi_of_epi_map inferInstance
  exact ⟨_, Projective.factorThru_comp f j⟩

/-- The ordinary shift of the comparison and the comparison of the
relative shift agree up to the displayed sign. -/
theorem absolute_range (n : ℕ) (t : Ext.{w} X W (n+1)) :
    h.exact.extClass.comp t (Nat.one_add (n+1)) ∈ LinearMap.range ((res Z).absolute k W (n+2)) ↔
      t ∈ LinearMap.range ((res X).absolute k W (n+1)) := by
  have b := Resolves.shift_bijective k W n h.exact
  have e (x : H X W (n+1)) :
      (res Z).absolute k W (n+2) (h.connect a k W (n+1) x) =
        h.exact.extClass.comp ((res X).absolute k W (n+1) ((-1 : ℤ)^(n+1) • x)) (Nat.one_add _) := by
    rw [absolute_connect, map_zsmul]
    exact (map_zsmul (h.exact.extClass.precompOfLinear k W (Nat.one_add (n+1))) _ _).symm
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := h.connect_surjective a k W (n+1) relative y
    exact ⟨_, b.injective ((e x).symm.trans hy)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, by rw [e ((-1 : ℤ)^(n+1) • x), smul_smul, ← mul_pow, neg_one_mul,
      neg_neg, one_pow, one_smul]⟩

include h in
theorem absolute_two_injective : Function.Injective ((res Z).absolute k W 2) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨x, rfl⟩ := h.connect_surjective a k W 1 relative y
  rw [absolute_connect, pow_one, neg_one_smul, neg_eq_zero] at hy
  have e := (Resolves.shift_bijective k W 0 h.exact).injective (hy.trans (map_zero _).symm)
  rw [(res X).absolute_one_injective k W (e.trans (map_zero _).symm), map_zero]

end AllowableExact

namespace AllowableExact

variable {i : X ⟶ Y} {q : Y ⟶ Z} (h : AllowableExact U i q) [Projective Y]

/-- A degree-two class, expressed as the ordinary dimension shift
of a one-extension, is relative exactly when that extension splits
after applying `U`. -/
theorem absolute_two_mem_iff {S : C} {j : W ⟶ S} {p : S ⟶ X} {e : j ≫ p = 0}
    (s : (ShortComplex.mk j p e).ShortExact) :
    h.exact.extClass.comp s.extClass rfl ∈ LinearMap.range ((res Z).absolute k W 2) ↔
      IsSplitEpi (U.map p) := by
  rw [h.absolute_range a k 0 s.extClass]
  have e : (res X).absolute k W 1 = (res X).toExtension k W 0 :=
    LinearMap.ext ((res X).absolute_one k W)
  rw [e]
  exact (res X).extClass_mem_range k W 0 s

end AllowableExact

end CatLib
