/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:12:19 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Forms.Resolution
public import CatLib.TensorCategory.Semisimple.Criteria
public import CatLib.CategoryTheory.Linear.ScalarEndomorphisms

/-! # Positive adjoints from resolutions

On a simple representative the adjoint is complex conjugation by
Schur's lemma. Resolving the source and target lets one check
involutivity and positivity using only these scalar entries.
-/

@[expose] public section
noncomputable section
namespace CatLib.ContravariantTensor
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {D : ContravariantTensor C}
  {s : D.SimpleForms} {X Y : C} {p : D.Form X} {q : D.Form Y}

/-- The adjoint on simple representatives is involutive and its square
norm is a positive real scalar on every nonzero map. -/
theorem simple_entry (s : D.SimpleForms) {i j : SimpleClass C} (f : i.rep ⟶ j.rep) :
    D.adj (s j) (s i) (D.adj (s i) (s j) f) = f ∧
      ∃ r : ℝ, 0 ≤ r ∧ (f ≠ 0 → 0 < r) ∧ f ≫ D.adj (s i) (s j) f = (r : ℂ) • 𝟙 _ := by
  by_cases ne : f = 0
  · subst f
    exact ⟨by simp,0,le_rfl,by simp,by simp⟩
  have := isIso_of_hom_simple ne
  have ij := SimpleClass.eq_of_iso (asIso f)
  subst j
  let := IsMultifusionCategory.schur ℂ (C := C)
  have : Module.Finite ℂ (End i.rep) := Module.Finite.equiv (End.linearEquiv (R := ℂ)).symm
  obtain ⟨z,rfl⟩ := exists_smul_id_eq (bijective_algebraMap_end_of_simple ℂ i.rep) f
  refine ⟨by simp [adj_smul],Complex.normSq z,Complex.normSq_nonneg z,
    fun _ => Complex.normSq_pos.mpr (fun hz => ne (by simp [hz])),?_⟩
  rw [adj_smul,adj_id,Linear.smul_comp,id_comp,smul_smul,Complex.mul_conj]

theorem Admissible.involutive (a : D.Admissible s p) (b : D.Admissible s q)
    (f : X ⟶ Y) : D.adj q p (D.adj p q f) = f := by
  obtain ⟨A⟩ := a
  obtain ⟨B⟩ := b
  have ext (g h : X ⟶ Y) (u : ∀ i j, A.ι i ≫ g ≫ B.π j = A.ι i ≫ h ≫ B.π j) : g = h := by
    have l (i) : A.ι i ≫ g = A.ι i ≫ h := by
      rw [← comp_id g,← comp_id h,← B.total,Preadditive.comp_sum,Preadditive.comp_sum,
        Preadditive.comp_sum,Preadditive.comp_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← assoc g,← assoc h,← assoc (A.ι i),← assoc (A.ι i) (h ≫ _),u]
    rw [← id_comp g,← id_comp h,← A.total,Preadditive.sum_comp,Preadditive.sum_comp]
    simp only [assoc,l]
  apply ext
  intro i j
  have h := (simple_entry s (A.ι i ≫ f ≫ B.π j)).1
  rw [D.adj_comp _ p,D.adj_comp p q,A.adj_ι,B.adj_π,D.adj_comp _ p,
    D.adj_comp _ q,A.adj_π,B.adj_ι] at h
  exact h

/-- The norm on a simple source is a sum of squared absolute values. -/
theorem Admissible.positive_simple {i : SimpleClass C} (b : D.Admissible s q)
    (f : i.rep ⟶ Y) (ne : f ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ f ≫ D.adj (s i) q f = (r : ℂ) • 𝟙 _ := by
  obtain ⟨B⟩ := b
  choose r hr hn he using fun j => (simple_entry s (f ≫ B.π j)).2
  obtain ⟨j,hj⟩ : ∃ j, f ≫ B.π j ≠ 0 := by
    by_contra! hz
    exact ne (by rw [← comp_id f,← B.total,Preadditive.comp_sum]; simp [← assoc,hz])
  refine ⟨∑ j, r j,Finset.sum_pos' (fun i _ => hr i) ⟨j,Finset.mem_univ _,hn j hj⟩,?_⟩
  conv_lhs => lhs; rw [← comp_id f]
  rw [Complex.ofReal_sum,Finset.sum_smul,← B.total,
    Preadditive.comp_sum,Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro l _
  rw [← he,D.adj_comp _ q,B.adj_π]
  simp only [assoc]

/-- Any scalar adjoint square of a nonzero map is positive. -/
theorem Admissible.positive (a : D.Admissible s p) (b : D.Admissible s q)
    (f : X ⟶ Y) (c : ℂ) (ne : f ≠ 0) (h : f ≫ D.adj p q f = c • 𝟙 _) :
    ∃ r : ℝ, 0 < r ∧ c = r := by
  obtain ⟨A⟩ := a
  obtain ⟨i,hi⟩ : ∃ i, A.ι i ≫ f ≠ 0 := by
    by_contra! hz
    exact ne (by rw [← id_comp f,← A.total,Preadditive.sum_comp]; simp [assoc,hz])
  obtain ⟨u,hu,eu⟩ := Admissible.positive_simple ⟨A⟩ (A.ι i)
    (fun hz => hi (by rw [hz,zero_comp]))
  obtain ⟨v,hv,ev⟩ := b.positive_simple (A.ι i ≫ f) hi
  refine ⟨v/u,div_pos hv hu,?_⟩
  rw [Complex.ofReal_div,eq_div_iff (by exact_mod_cast hu.ne')]
  apply smul_left_injective ℂ (id_nonzero (A.label i).rep)
  change _ • 𝟙 _ = _ • 𝟙 _
  rw [← smul_smul,← eu,← ev,D.adj_comp _ p,assoc (A.ι i) f,← assoc f,h,
    Linear.smul_comp,id_comp,Linear.comp_smul]

theorem Admissible.proper (a : D.Admissible s p) (b : D.Admissible s q)
    (f : X ⟶ Y) (h : D.adj p q f ≫ f = 0) : f = 0 := by
  by_contra ne
  have n : D.adj p q f ≠ 0 := by
    intro eq
    exact ne (by rw [← a.involutive b f,eq,adj_zero])
  obtain ⟨u,hu,e⟩ := b.positive a _ 0 n (by rw [a.involutive b f,h,zero_smul])
  exact hu.ne' (by exact_mod_cast e.symm)

end CatLib.ContravariantTensor
