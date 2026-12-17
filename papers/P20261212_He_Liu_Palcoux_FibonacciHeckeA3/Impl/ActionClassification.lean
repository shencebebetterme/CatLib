/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions.Exhaustive
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Symmetry
public import CatLib.FusionCategory.FibonacciAction

/-! # Theorem 6.1 for an arbitrary indecomposable semisimple action

Minimize the positive module dimension, apply the integral Gram exclusions
to its cyclic column, then recover the generator matrices by the integral
left inverse. The ten possibilities concern actions on simple classes.
A given action on simples can have more than one categorical lift.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Actions
open CategoryTheory MonoidalCategory MonoidalLeftAction Matrix
open scoped Classical MonoidalLeftAction goldenRatio

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- A column with eigenvalue strictly between one and two cannot have
a loop at the smallest weight. -/
private theorem no_loop {ι : Type*} [Fintype ι] (n : ι → ℤ) (nn : ∀ i, 0 ≤ n i)
    (d : ι → ℝ) (m : ι) (min : ∀ i, d m ≤ d i) (pos : 0 < d m)
    (weight : ∑ i, (n i : ℝ) * d i = φ * d m) : n m = 0 := by
  have low : d m < φ * d m := by simpa using mul_lt_mul_of_pos_right Real.one_lt_goldenRatio pos
  have high := mul_lt_mul_of_pos_right Real.goldenRatio_lt_two pos
  by_contra nz
  have lt (i) (ne : n i ≠ 0) : d m ≤ (n i : ℝ) * d i := by
    have h : 1 ≤ n i := by have := nn i; omega
    exact (min i).trans (le_mul_of_one_le_left (pos.le.trans (min i)) (by exact_mod_cast h))
  have zero (i) (hi : i ≠ m) : n i = 0 := by
    by_contra hn
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at weight
    have b := Finset.single_le_sum (s := Finset.univ.erase m)
      (f := fun i => (n i : ℝ) * d i)
      (fun j _ => mul_nonneg (by exact_mod_cast nn j) (pos.le.trans (min j)))
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    linarith [lt m nz, lt i hn]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _) (by
    intro i _ hi
    simp [zero i hi])] at weight
  have h := mul_right_cancel₀ pos.ne' weight
  have one : 1 < n m := by exact_mod_cast (h.symm ▸ Real.one_lt_goldenRatio : (1:ℝ) < n m)
  have two : n m < 2 := by exact_mod_cast (h.symm ▸ Real.goldenRatio_lt_two : (n m : ℝ) < 2)
  omega

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C]
    (e : Fin 24 ≃ SimpleClass C) (unit : e 0 = fusionUnitClass k)
    (sd : ∀ c, ((e (generator c)).rep)ᘁ ≅ (e (generator c)).rep)
    (fusion : ∀ v c j, categoryTable k e v (generator c) j = rank24.N c v j)
    {M : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [Fintype (SimpleClass M)] (ss : ∀ X : M, IsFiniteSemisimple X)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))

include unit sd fusion ss irr in
/-- Every minimum simple yields one of the ten profiles, with the minimum
as the root of the corresponding triple. -/
theorem classify_minimum {d : M → ℝ} (hd : IsModuleFPDimension (C := C) k d)
    (m : SimpleClass M) (min : ∀ i : SimpleClass M, d m.rep ≤ d i.rep) :
    ∃ r : Model, (∀ v, Module.finrank k (m.rep ⟶ (e v).rep ⊙ₗ m.rep) = r.profile v) ∧
      ∃ f : Fin r.rank ≃ SimpleClass M, f r.root = m ∧ ∀ c i j,
        moduleActionMatrix k (e (generator c)).rep (f i) (f j) = (r.triple.N c i j : ℤ) := by
  let R := fun i => moduleActionMatrix (M := M) k (e i).rep
  let w := fun i : SimpleClass M => d i.rep
  have u : (e 0).rep ≅ 𝟙_ C := eqToIso (congrArg SimpleClass.rep unit) ≪≫ fusionUnitClassRepIso k
  have iso {X Y : C} (h : X ≅ Y) :
      moduleActionMatrix (M := M) k X = moduleActionMatrix (M := M) k Y := by
    ext i j
    exact congrArg Nat.cast (Linear.homCongr k (Iso.refl i.rep)
      ((actionRight C j.rep).mapIso h)).finrank_eq
  have base : R 0 = 1 := (iso u).trans (moduleActionMatrix_unit k)
  have sym : ∀ c, (R (generator c))ᵀ = R (generator c) :=
    fun c => (moduleActionMatrix_rightDual k ss _).symm.trans (iso (sd c))
  have weights (v) : ∑ i, (R v i m : ℝ) * w i = φ ^ (word v).length * w m := by
    rw [← hecke_dimensions k e unit fusion]
    exact IsModuleFPDimension.actionMatrix k ss hd _ _
  have diag (c) : R (generator c) m m = 0 := by
    apply no_loop (fun i => R (generator c) i m) (fun _ => Int.natCast_nonneg _) w m min
      (hd.simple_pos m)
    rw [weights, (show ∀ a, (word (generator a)).length = 1 from by decide +kernel), pow_one]
  obtain ⟨r, hr⟩ := Exhaustive.profile R base (generator_rule k e fusion ss) sym m diag
    (fun _ => Int.natCast_nonneg _) w min (hd.simple_pos m) weights
  have hdg (v) : Module.finrank k (m.rep ⟶ (e v).rep ⊙ₗ m.rep) = r.profile v :=
    Nat.cast_injective (R := ℤ) (hr v)
  exact ⟨r, hdg, Model.action_of_diagonal k e u sd fusion ss r irr m hdg⟩

include unit sd fusion ss irr in
/-- Theorem 6.1. With the three generator labels fixed, every nonempty
indecomposable finite semisimple module category realizes exactly one row. -/
theorem theorem6_1 [FiniteAbelianCategory k M] [Nonempty (SimpleClass M)] :
    ∃! r : Model, ∃ f : Fin r.rank ≃ SimpleClass M, ∀ c i j,
      moduleActionMatrix k (e (generator c)).rep (f i) (f j) = (r.triple.N c i j : ℤ) := by
  obtain ⟨d, ⟨hd, _⟩, _⟩ := existsUnique_moduleFPDimension k irr ss
  obtain ⟨m, _, h⟩ := Finset.exists_min_image Finset.univ (fun i : SimpleClass M => d i.rep)
    Finset.univ_nonempty
  obtain ⟨r, _, f, _, hf⟩ := classify_minimum k e unit sd fusion ss irr hd m
    (fun i => h i (Finset.mem_univ i))
  refine ⟨r, ⟨f, hf⟩, ?_⟩
  rintro s ⟨g, hg⟩
  apply (s.isomorphic_iff r).mp
  refine ⟨g.trans f.symm, fun c i j => ?_⟩
  apply Nat.cast_injective (R := ℤ)
  rw [← hg, ← hf]
  simp

end CatLib.MoritaClassification.Actions
