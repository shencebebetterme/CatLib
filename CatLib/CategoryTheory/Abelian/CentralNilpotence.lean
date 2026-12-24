/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:34:59 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Finite
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.RingTheory.Nilpotent.Basic

/-! # Nilpotence of central operators on finite-length objects -/

@[expose] public section
namespace CatLib
open CategoryTheory Limits

variable {C : Type*} [Category* C] [Abelian C]

omit [Abelian C] in
theorem natural_power (a : ∀ X : C, End X)
    (h : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (a Y).asHom = (a X).asHom ≫ f)
    {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    f ≫ (a Y ^ n).asHom = (a X ^ n).asHom ≫ f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,End.mul_asHom,End.mul_asHom,← Category.assoc,h f,
      Category.assoc,ih,Category.assoc]

/-- A natural endomorphism killing every simple is locally nilpotent
on finite-length objects. -/
theorem HasFiniteLength.central_nilpotent (a : ∀ X : C, End X)
    (h : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (a Y).asHom = (a X).asHom ≫ f)
    (z : ∀ X : C, Simple X → a X = 0) {X : C} (l : HasFiniteLength X) : IsNilpotent (a X) := by
  obtain ⟨s⟩ := l
  induction s with
  | zero hz => exact ⟨1,End.ext (hz.eq_of_src _ _)⟩
  | snoc S e sim _ ih =>
    obtain ⟨n,hn⟩ := ih
    have q : (a S.X₂).asHom ≫ S.g = 0 := by
      rw [← h S.g,z S.X₃ sim,End.zero_asHom,comp_zero]
    have := e.mono_f
    obtain ⟨t,w⟩ := e.exact.lift' _ q
    refine ⟨n+1,End.ext ?_⟩
    rw [pow_succ,End.mul_asHom,← w,Category.assoc,natural_power a h S.f n,hn,
      End.zero_asHom,zero_comp,comp_zero,End.zero_asHom]

/-- A common exponent on simples works up to unipotence on every object. -/
theorem HasFiniteLength.central_unipotent (a : ∀ X : C, End X)
    (h : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (a Y).asHom = (a X).asHom ≫ f)
    (n : ℕ) (z : ∀ X : C, Simple X → a X ^ n = 1)
    {X : C} (l : HasFiniteLength X) : IsNilpotent (a X ^ n - 1) := by
  apply l.central_nilpotent (fun X => a X ^ n - 1)
  · intro X Y f
    rw [End.sub_asHom,End.sub_asHom,End.one_asHom,End.one_asHom,Preadditive.comp_sub,
      Preadditive.sub_comp,Category.id_comp,Category.comp_id,natural_power a h f n]
  · intro X s
    exact sub_eq_zero.mpr (z X s)


theorem map_unipotent {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D)
    [F.Additive] {X : C} {a : End X} {n : ℕ} (h : IsNilpotent (a^n - 1)) :
    IsNilpotent (F.mapEnd X a ^ n - 1) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m,?_⟩
  have e : F.mapEnd X (a^n - 1) = F.mapEnd X a ^ n - 1 := by
    rw [← map_pow]
    apply End.ext
    change F.map ((a^n).asHom - 𝟙 X) = F.map (a^n).asHom - 𝟙 (F.obj X)
    rw [F.map_sub,F.map_id]
  rw [← e,← map_pow,hm]
  exact End.ext (F.map_zero X X)

variable {R : Type*} [Ring R] {a b : R}

theorem unipotent_mul (c : Commute a b) (ha : IsNilpotent (a-1)) (hb : IsNilpotent (b-1)) :
    IsNilpotent (a*b-1) := by
  have u := c.sub_left (Commute.one_left b)
  have v := u.isNilpotent_mul_right ha
  have w := (u.mul_left (Commute.refl b)).sub_right (Commute.one_right _)
  simpa only [sub_mul,one_mul,sub_add_sub_cancel] using w.isNilpotent_add v hb

theorem unipotent_cancel (c : Commute a b) (h : IsNilpotent (a*b-1)) (hb : IsNilpotent (b-1)) :
    IsNilpotent (a-1) := by
  have v := (c.sub_right (Commute.one_right a)).isNilpotent_mul_left hb
  have w : Commute (a*b-1) (a*(b-1)) :=
    (((Commute.refl a).mul_left c.symm).mul_right
      ((c.mul_left (Commute.refl b)).sub_right (Commute.one_right _))).sub_left
        (Commute.one_left _)
  rw [show a-1 = a*b-1-a*(b-1) by rw [mul_sub,mul_one]; abel]
  exact w.isNilpotent_sub h v

end CatLib
