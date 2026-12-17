/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:11:39 +08:00
-/
module

public import CatLib.Modular.WZW.DividedPowers
public import CatLib.Modular.WZW.BasicForm
public import CatLib.LieTheory.RootSystem.Weights
public import CatLib.HopfAlgebra.Quantum.DividedPowerPivot

/-! # The WZW pivot in every Dynkin type

The sum of all positive roots is twice the Weyl vector. Express it
as a word of simple roots. Each simple coroot evaluates to two on
that word, so the associated group-like element implements the square
of the antipode in the divided-power Hopf algebra at every WZW level.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory QuantumGroup LieTheory
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType)

/-- The sum of the simple roots spelled by a torus word. -/
def rootWord (w : List (Fin t.rank)) : Fin t.rank → ℝ :=
  (w.map fun i => (t.rootPairing ℝ).root (t.simpleIndex ℝ i)).sum

private theorem sum_rootWord {I : Type*} (s : Finset I) (f : I → Fin t.rank → ℝ)
    (h : ∀ i ∈ s, ∃ w, t.rootWord w = f i) :
    ∃ w, t.rootWord w = ∑ i ∈ s, f i := by
  refine s.sum_induction f (fun x => ∃ w, t.rootWord w = x) ?_ ⟨[],rfl⟩ h
  rintro _ _ ⟨w,rfl⟩ ⟨v,rfl⟩
  exact ⟨w ++ v, by simp only [rootWord, List.map_append, List.sum_append]⟩

/-- A positive root can be represented by a word in the simple roots. -/
theorem positive_rootWord (i : (t.realisation ℝ).idx) (hi : (t.base ℝ).IsPos i) :
    ∃ w, t.rootWord w = (t.rootPairing ℝ).root i := by
  obtain ⟨f, -, hf, he⟩ := (t.base ℝ).exists_root_eq_sum_int i
  have hf' : 0 < f := by
    refine hf.resolve_right fun hn => ?_
    rw [RootPairing.Base.isPos_iff, (t.base ℝ).height_eq_sum he] at hi
    exact hi.not_ge (Finset.sum_nonpos fun j _ => hn.le j)
  rw [he]
  apply sum_rootWord
  intro j hj
  obtain ⟨a,ha⟩ := (t.simpleIndex ℝ).surjective ⟨j,hj⟩
  refine ⟨List.replicate (f j).toNat a, ?_⟩
  have hn : 0 ≤ f j := hf'.le j
  simp only [rootWord, List.map_replicate, List.sum_replicate, ha]
  rw [← Nat.cast_smul_eq_nsmul ℤ, Int.toNat_of_nonneg hn]

theorem exists_twice_weyl_word [Fintype (t.realisation ℝ).idx] :
    ∃ w, t.rootWord w = (2 : ℝ) • weylVector (t.rootPairing ℝ) (t.base ℝ) := by
  classical
  rw [weylVector, smul_inv_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
  exact t.sum_rootWord _ _ fun i hi => t.positive_rootWord i (Finset.mem_filter.mp hi).2

/-- A choice of word representing twice the Weyl vector. -/
def pivotWord : List (Fin t.rank) :=
  letI := Fintype.ofFinite (t.realisation ℝ).idx
  t.exists_twice_weyl_word.choose

theorem pivotWord_coroot (j : Fin t.rank) :
    (t.rootPairing ℝ).coroot' (t.simpleIndex ℝ j) (t.rootWord t.pivotWord) = 2 := by
  let := Fintype.ofFinite (t.realisation ℝ).idx
  rw [pivotWord, t.exists_twice_weyl_word.choose_spec, map_smul,
    coroot_weylVector _ _ (t.simpleIndex ℝ j).property, smul_eq_mul, mul_one]

variable (k : ℕ)

theorem wordPairing_eq (w : List (Fin t.rank)) (j : Fin t.rank) :
    (wordPairing (t.quantumDatum k) w j : ℝ) =
      (t.d j : ℝ) * (t.rootPairing ℝ).coroot' (t.simpleIndex ℝ j) (t.rootWord w) := by
  induction w with
  | nil => simp [wordPairing, rootWord]
  | cons i w ih =>
    change (((t.d i : ℤ) * t.cartan j i + wordPairing (t.quantumDatum k) w j : ℤ) : ℝ) =
      (t.d j : ℝ) * (t.rootPairing ℝ).coroot' (t.simpleIndex ℝ j)
        ((t.rootPairing ℝ).root (t.simpleIndex ℝ i) + t.rootWord w)
    rw [t.cartan_symmetrized i j, Int.cast_add, ih, map_add,
      RootPairing.coroot_root_eq_pairing, t.simple_pairing_real, mul_add, Int.cast_mul,
      Int.cast_natCast]

theorem pivotWord_pairing (j : Fin t.rank) :
    wordPairing (t.quantumDatum k) t.pivotWord j = (t.d j : ℤ) * 2 := by
  have h := t.wordPairing_eq k t.pivotWord j
  rw [t.pivotWord_coroot] at h
  exact_mod_cast h

/-- The element `K_{2ρ}` of the specialized algebra. -/
def pivot : (t.restricted k)ˣ := Lusztig.specializedWord (t.quantumDatum k) t.pivotWord

theorem pivot_groupLike : IsGroupLikeElem ℂ (t.pivot k).val :=
  Lusztig.specializedWord_groupLike (t.quantumDatum k) t.pivotWord

theorem antipode_sq (x : t.restricted k) :
    HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ x) =
      (t.pivot k).val * x * (t.pivot k).inv :=
  Lusztig.antipode_sq_of_wordPairing (t.quantumDatum k) t.pivotWord (t.pivotWord_pairing k) x

/-- Pivotal structure on all finite-dimensional modules over the specialized Hopf algebra. -/
def pivotal : PivotalStructure (FiniteModuleRep ℂ (t.restricted k)) :=
  Lusztig.pivotalOfWord (t.quantumDatum k) t.pivotWord (t.pivotWord_pairing k)

end CatLib.WZW.DynkinType
