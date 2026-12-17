/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.MixedFour
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.MixedTwo
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.X5Transport

/-! # The type I module in Theorem 8.3

For the mixed module over the exceptional category, normalization of
the dimensions and symmetry of the first generating matrix force the
Gram coefficients. The congruence proof in `MixedFour` then applies.
On the type I side, the internal end of a minimum simple is the
unique separable algebra on the unit and the fifth simple.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.MixedFour
open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom Limits Matrix Finset
open MixedTwo
open scoped goldenRatio MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
universe v

variable {C M N : Type*} [Category.{v} C] [FusionCategory ℂ C]
    [Category.{v} M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M ℂ] [Fintype (SimpleClass M)]
    [Category.{v} N] [Abelian N] [Linear ℂ N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N ℂ] [Fintype (SimpleClass N)]
    {e : Fin 7 ≃ SimpleClass C} (R : Rules e) (D : Scaled e M 2)
    (count : Fintype.card (SimpleClass M) = 6)
local instance : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
local notation "A" => matrices (M := M) e

/-- The induced profiles satisfy the modular test in §8. -/
def columns : Columns (SimpleClass M) where
  a i := (D.p i).1
  b i := (D.p i).2
  card := count
  pos i := by
    have h := D.hd.simple_pos i
    rw [D.value] at h
    by_contra bad
    have z : (D.p i).1 = 0 := by omega
    have z' : (D.p i).2 = 0 := by omega
    simp [z, z'] at h
  xx := by have := (Scaled.gram R D).1; omega
  xy := by have := (Scaled.gram R D).2.1; omega
  yy := by have := (Scaled.gram R D).2.2; omega
  pair i j := by
    have h := (Scaled.pair R D i j).2
    rw [← Int.natCast_dvd_natCast]
    push_cast
    simp only [MixedTwo.a, MixedTwo.b, Nat.cast_ofNat] at h
    omega

variable (dual : ((e 3).rep)ᘁ ≅ (e 4).rep)
include dual R in
/-- Duality forces the two middle multiplicities to agree. In
dimension `4 + 6φ` this leaves just the two desired summands. -/
theorem diagonal (i : SimpleClass M) (lo : D.p i = (1,1)) :
    ProfileIIDiagonal (e 5).rep i := by
  have duality : A 3 i i = A 4 i i := by
    unfold matrices
    rw [← Matrix.transpose_apply (moduleActionMatrix ℂ (e 3).rep) i i,
      ← moduleActionMatrix_rightDual ℂ D.ss]
    exact congrArg Nat.cast (Linear.homCongr ℂ (Iso.refl i.rep)
      ((actionRight C i.rep).mapIso dual)).finrank_eq
  have unit : A 0 i i = 1 := by rw [Mixed.unit R, Matrix.one_apply_eq]
  have pos (s) : 0 ≤ A s i i := Int.natCast_nonneg _
  obtain ⟨a,b⟩ := Scaled.pair R D i i
  norm_num [MixedTwo.a, MixedTwo.b, lo] at a b
  have diag : ∀ t, A t i i = (if t = 0 then 1 else 0) + (if t = 5 then 1 else 0) := by
    have := pos 1
    have := pos 2
    have := pos 3
    have := pos 5
    have := pos 6
    intro t
    fin_cases t <;> norm_num <;> omega
  intro j
  obtain ⟨t,rfl⟩ := e.surjective j
  have hu : SimpleClass.of (𝟙_ C) = e 0 := R.unit.symm
  rw [hu, SimpleClass.of_rep, e.injective.eq_iff, e.injective.eq_iff]
  by_cases h : t = 0 <;> by_cases g : t = 5 <;> simpa [h,g,matrices] using diag t

include dual in
/-- Any two modules with a minimum on this shading give isomorphic
internal-end algebras, hence equivalent module categories. -/
theorem typeI_unique (E : Scaled e N 2) (count' : Fintype.card (SimpleClass N) = 6)
    (cells : AlgebraX5.Presentation (e 5).rep)
    (hm : (columns R D count).HasMinimum) (hn : (columns R E count').HasMinimum) :
    Nonempty (ModuleEquivalence C M N) := by
  obtain ⟨i,x,y⟩ := hm
  obtain ⟨j,u,v⟩ := hn
  have dm := diagonal R D dual i (Prod.ext x y)
  have dn := diagonal R E dual j (Prod.ext u v)
  let hm (m : M) := fusionWitness (C := C) ℂ i.rep m
  let hn (n : N) := fusionWitness (C := C) ℂ j.rep n
  obtain ⟨a⟩ := carrierOfDiagonal D.ss i hm dm
  obtain ⟨b⟩ := carrierOfDiagonal E.ss j hn dn
  obtain ⟨B,_,_,_,uniq⟩ := cells
  obtain ⟨s⟩ := uniq (endAlgebra (hm i.rep)) a (separable_endAlgebra ℂ hm D.ss)
  obtain ⟨t⟩ := uniq (endAlgebra (hn j.rep)) b (separable_endAlgebra ℂ hn E.ss)
  let F := reconstructionFromSimple D.ss D.irr i hm
  let G := reconstructionFromSimple E.ss E.irr j hn
  exact ⟨(F.trans (TwoCategory.rightModulesEquivalence (s ≪≫ t.symm))).trans G.inverse⟩

end CatLib.MoritaClassification.MixedFour
