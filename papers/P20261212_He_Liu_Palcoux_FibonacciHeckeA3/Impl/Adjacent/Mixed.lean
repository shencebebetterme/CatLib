/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.MixedNormalized
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.ModuleClasses

/-! # The mixed dimensions in §§7 and 8

The scale factor of a functor between two rank-two categories lies in
the nonnegative integer span of 1 and φ. Changing the target to the
rank-four category multiplies the scale by √2 because both copies of the
endpoint action occur with equal multiplicities.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeRules
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory Actions
open scoped goldenRatio MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    (M N : SemisimpleModuleModel.{u} ℂ C)

local notation "K" => RightExactModuleFunctor C M.carrier N.carrier ℂ
local notation "D" => (DualModuleCategory C M.carrier ℂ)ᴹᵒᵖ

/-- The fusion structure on the reverse dual acting by precomposition. -/
@[instance_reducible] def mixedFusion : FusionCategory ℂ D := by
  let := finite_model M
  let := M.nonzero
  let := DualModuleCategory.fusion ℂ M.semisimple M.indecomposable
  exact FusionCategory.reverseTensor (C := DualModuleCategory C M.carrier ℂ) (k := ℂ)

/-- The abelian structure on the category of module functors. -/
@[instance_reducible] def mixedAbelian : Abelian K := by
  let := finite_model M
  let := finite_model N
  exact RightExactModuleFunctor.abelian ℂ C M.carrier N.carrier

attribute [local instance] mixedAbelian mixedFusion

/-- The finite abelian structure on the category of module functors. -/
theorem mixedFinite : FiniteAbelianCategory ℂ K := by
  let := finite_model M
  let := finite_model N
  exact RightExactModuleFunctor.finiteAbelian ℂ C M.carrier N.carrier

/-- The linearity of the reverse-dual action. -/
theorem mixedLinear : LinearModuleCategory D K ℂ := by
  let := finite_model M
  let := finite_model N
  exact precompositionLinearModuleCategory ℂ
    (show IsExactModuleAction C M.carrier from fun _ _ _ => projective_of_semisimple M.semisimple _)
    (show IsExactModuleAction C N.carrier from fun _ _ _ => projective_of_semisimple N.semisimple _)

/-- The mixed category is nonempty and semisimple, with indecomposable action. -/
theorem mixedSemisimple :
    (∀ F : K, IsFiniteSemisimple F) ∧ Nonempty (SimpleClass K) ∧
      IsIndecomposableSemisimpleAction (C := D) (M := K) := by
  let := finite_model M
  let := finite_model N
  let := M.nonzero
  let := N.nonzero
  exact mixed_semisimple M.semisimple N.semisimple M.indecomposable N.indecomposable

/-- A fixed normalized dimension on each source module category. -/
def mixedWeight : M.carrier → ℝ := by
  let := finite_model M
  let := M.nonzero
  let := SimpleClass.fintype ℂ M.carrier
  exact (existsUnique_moduleFPDimension ℂ M.indecomposable M.semisimple).exists.choose

theorem mixedWeight_spec [ft : Fintype (SimpleClass M.carrier)] :
    IsModuleFPDimension (C := C) ℂ (mixedWeight M) ∧
      (∑ i : SimpleClass M.carrier, mixedWeight M i.rep ^ 2) = fusionGlobalFPDim (C := C) ℂ := by
  let := finite_model M
  let := M.nonzero
  let f := SimpleClass.fintype ℂ M.carrier
  rw [Subsingleton.elim ft f]
  exact (existsUnique_moduleFPDimension ℂ M.indecomposable M.semisimple).exists.choose_spec

/-- Compare all mixed dimensions using fixed choices for M and N. -/
theorem mixed_scale [Fintype (SimpleClass K)] :
    letI := (mixedFusion M).rigid
    ∃ w : K → ℝ, IsModuleFPDimension (C := D) ℂ w ∧
      (∑ j : SimpleClass K, w j.rep ^ 2) = fusionGlobalFPDim (C := D) ℂ ∧
      ∀ (F : K) (m : M.carrier), mixedWeight N (F.obj.toFunctor.obj m) = w F * mixedWeight M m := by
  let := finite_model M
  let := finite_model N
  let := M.nonzero
  let := N.nonzero
  let := SimpleClass.fintype ℂ M.carrier
  let := SimpleClass.fintype ℂ N.carrier
  obtain ⟨hd,nm⟩ := mixedWeight_spec M
  obtain ⟨ht,nn⟩ := mixedWeight_spec N
  exact mixed_dimension hd ht M.semisimple N.semisimple M.indecomposable N.indecomposable nm nn

variable {M N} (H : HeckeRules C)

theorem weights_two (M : SemisimpleModuleModel.{u} ℂ C) [Fintype (SimpleClass M.carrier)]
    (f : Fin 2 ≃ SimpleClass M.carrier)
    (hf : ∀ c i j, moduleActionMatrix ℂ (H.e (generator c)).rep (f i) (f j) = (rank2.N c i j : ℤ)) :
    mixedWeight M (f 1).rep = φ * mixedWeight M (f 0).rep ∧
    (1 + φ^2) * mixedWeight M (f 0).rep ^ 2 = fusionGlobalFPDim (C := C) ℂ := by
  obtain ⟨d, h⟩ := mixedWeight_spec M
  have a := IsModuleFPDimension.actionMatrix ℂ M.semisimple d (H.e (generator 0)).rep (f 0)
  rw [← f.sum_comp, Fin.sum_univ_two, hf, hf, hecke_dimensions ℂ H.e H.unit H.fusion,
    show (word (generator 0)).length = 1 from rfl] at a
  norm_num [rank2, Triple.N] at a
  rw [← f.sum_comp, Fin.sum_univ_two, a] at h
  exact ⟨a, by rw [← h]; ring⟩

theorem weights_four [Fintype (SimpleClass N.carrier)]
    (g : Fin 4 ≃ SimpleClass N.carrier)
    (hg : ∀ c i j, moduleActionMatrix ℂ (H.e (generator c)).rep (g i) (g j) = (rank4.N c i j : ℤ)) :
    mixedWeight N (g 1).rep = φ * mixedWeight N (g 0).rep ∧
    mixedWeight N (g 2).rep = φ * mixedWeight N (g 0).rep ∧
    mixedWeight N (g 3).rep = mixedWeight N (g 0).rep ∧
    (1 + φ^2) * (2 * mixedWeight N (g 0).rep ^ 2) = fusionGlobalFPDim (C := C) ℂ := by
  obtain ⟨d, h⟩ := mixedWeight_spec N
  have entry (c : Color) (i : Fin 4) := IsModuleFPDimension.actionMatrix ℂ N.semisimple d
    (H.e (generator c)).rep (g i)
  have h1 := entry 0 0
  have h2 := entry 1 0
  have h3 := entry 0 3
  have len (c) : (word (generator c)).length = 1 := by revert c; decide
  rw [← g.sum_comp, Fin.sum_univ_four] at h
  rw [← g.sum_comp, Fin.sum_univ_four, hecke_dimensions ℂ H.e H.unit H.fusion, len] at h1 h2 h3
  simp only [hg] at h1 h2 h3
  norm_num [rank4, Triple.N] at h1 h2 h3
  have eq := mul_left_cancel₀ Real.goldenRatio_pos.ne' (h3.symm.trans h2)
  rw [h1, h2, eq] at h
  exact ⟨h1, h2, eq, by rw [← h]; ring⟩

/-- The two color equations at the lower source vertex identify
the multiplicities in the two endpoint blocks. -/
private theorem equal_pairs [Fintype (SimpleClass M.carrier)] [Fintype (SimpleClass N.carrier)]
    (f : Fin 2 ≃ SimpleClass M.carrier)
    (hf : ∀ c i j, moduleActionMatrix ℂ (H.e (generator c)).rep (f i) (f j) = (rank2.N c i j : ℤ))
    (g : Fin 4 ≃ SimpleClass N.carrier)
    (hg : ∀ c i j, moduleActionMatrix ℂ (H.e (generator c)).rep (g i) (g j) = (rank4.N c i j : ℤ))
    (F : K) :
    let p := fun i => Module.finrank ℂ ((g i).rep ⟶ F.obj.toFunctor.obj (f 0).rep)
    p 0 = p 3 ∧ p 1 = p 2 := by
  let T := F.obj.toFunctor
  let : T.Additive := rightExactFunctor_le_additiveFunctor _ _ T F.property.1
  let p (i) := Module.finrank ℂ ((g i).rep ⟶ T.obj (f 0).rep)
  have row (c : Color) (i : Fin 4) :
      ∑ j, p j * rank4.N c i j = Module.finrank ℂ ((g i).rep ⟶ T.obj (f 1).rep) := by
    let X := (H.e (generator c)).rep
    have h := (Linear.homCongr ℂ (Iso.refl (g i).rep)
      (Functor.LeftLinear.μₗIso T X (f 0).rep)).finrank_eq
    change Module.finrank ℂ ((g i).rep ⟶ (actionLeft N.carrier X).obj (T.obj (f 0).rep)) =
      Module.finrank ℂ ((g i).rep ⟶ T.obj (X ⊙ₗ (f 0).rep)) at h
    rw [(N.semisimple _).finrank_map_sum ℂ, (M.semisimple _).finrank_map_sum ℂ, ← g.sum_comp, ← f.sum_comp] at h
    have hm (j) : Module.finrank ℂ ((f j).rep ⟶ X ⊙ₗ (f 0).rep) = rank2.N c j 0 :=
      Int.ofNat_injective (hf c j 0)
    have hn (j) : Module.finrank ℂ ((g i).rep ⟶ (actionLeft N.carrier X).obj (g j).rep) =
        rank4.N c i j := Int.ofNat_injective (hg c i j)
    simp only [hm, hn, Fin.sum_univ_two, (show ∀ c, rank2.N c 0 0 = 0 by decide) c,
      (show ∀ c, rank2.N c 1 0 = 1 by decide) c, zero_mul, one_mul, zero_add] at h
    exact h
  have l := (row 0 0).trans (row 1 0).symm
  have r := (row 0 1).trans (row 1 1).symm
  norm_num [Fin.sum_univ_four, rank4, Triple.N] at l r
  exact ⟨by change p 0 = p 3; omega, l⟩

/-- The normalized mixed degrees for the rank-two target. -/
theorem mixed_two [Fintype (SimpleClass K)] (hm : H.Lifts M .r2) (hn : H.Lifts N .r2) :
    letI := (mixedFusion M).rigid
    ∃ w : K → ℝ, IsModuleFPDimension (C := D) ℂ w ∧
      (∑ j : SimpleClass K, w j.rep ^ 2) = fusionGlobalFPDim (C := D) ℂ ∧
      (∀ (F : K) (m : M.carrier), mixedWeight N (F.obj.toFunctor.obj m) = w F * mixedWeight M m) ∧
      ∃ p : SimpleClass K → ℕ × ℕ, ∀ i, w i.rep = ((p i).1 + (p i).2 * φ) := by
  let := finite_model M
  let := finite_model N
  let := SimpleClass.fintype ℂ M.carrier
  let := SimpleClass.fintype ℂ N.carrier
  obtain ⟨w, hw, nw, eval⟩ := mixed_scale M N
  obtain ⟨f, hf⟩ := hm
  change Fin 2 ≃ SimpleClass M.carrier at f
  obtain ⟨g, hg⟩ := hn
  change Fin 2 ≃ SimpleClass N.carrier at g
  obtain ⟨-, a⟩ := H.weights_two (M := M) f hf
  obtain ⟨b, c⟩ := H.weights_two (M := N) g hg
  let P (i : SimpleClass K) (j : Fin 2) :=
    Module.finrank ℂ ((g j).rep ⟶ i.rep.obj.toFunctor.obj (f 0).rep)
  refine ⟨w, hw, nw, eval, fun i => (P i 0, P i 1), fun i => ?_⟩
  let m := (f 0).rep
  let n := (g 0).rep
  have pm := (mixedWeight_spec M).1.simple_pos (f 0)
  have pn := (mixedWeight_spec N).1.simple_pos (g 0)
  have co : 0 < 1 + φ^2 := by positivity
  have eq := mul_left_cancel₀ co.ne' (a.trans c.symm)
  have scale : mixedWeight M m = mixedWeight N n := by
    exact (sq_eq_sq₀ pm.le pn.le).mp eq
  have dim := Frobenius.Local.dim_sum (mixedWeight_spec N).1 N.semisimple
    (i.rep.obj.toFunctor.obj m)
  rw [← g.sum_comp, Fin.sum_univ_two] at dim
  simp only [← (N.semisimple (i.rep.obj.toFunctor.obj m)).finrank_simple_swap ℂ] at dim
  apply mul_right_cancel₀ pm.ne'
  rw [← eval, ← dim, b]

  change (P i 0 : ℝ) * mixedWeight N n +
      (P i 1 : ℝ) * (φ * mixedWeight N n) =
    ((P i 0 : ℝ) + P i 1 * φ) * mixedWeight M m
  rw [scale]
  ring

/-- The normalized mixed degrees for the rank-four target. -/
theorem mixed_four [Fintype (SimpleClass K)] (hm : H.Lifts M .r2) (hn : H.Lifts N .r4) :
    letI := (mixedFusion M).rigid
    ∃ w : K → ℝ, IsModuleFPDimension (C := D) ℂ w ∧
      (∑ j : SimpleClass K, w j.rep ^ 2) = fusionGlobalFPDim (C := D) ℂ ∧
      (∀ (F : K) (m : M.carrier), mixedWeight N (F.obj.toFunctor.obj m) = w F * mixedWeight M m) ∧
      ∃ p : SimpleClass K → ℕ × ℕ, ∀ i, w i.rep = Real.sqrt 2 * ((p i).1 + (p i).2 * φ) := by
  let := finite_model M
  let := finite_model N
  let := SimpleClass.fintype ℂ M.carrier
  let := SimpleClass.fintype ℂ N.carrier
  obtain ⟨w, hw, nw, eval⟩ := mixed_scale M N
  obtain ⟨f, hf⟩ := hm
  change Fin 2 ≃ SimpleClass M.carrier at f
  obtain ⟨g, hg⟩ := hn
  change Fin 4 ≃ SimpleClass N.carrier at g
  obtain ⟨-, a⟩ := H.weights_two (M := M) f hf
  obtain ⟨b, c, s, z⟩ := H.weights_four (N := N) g hg
  let P (i : SimpleClass K) (j : Fin 4) :=
    Module.finrank ℂ ((g j).rep ⟶ i.rep.obj.toFunctor.obj (f 0).rep)
  refine ⟨w, hw, nw, eval, fun i => (P i 0, P i 1), fun i => ?_⟩
  let m := (f 0).rep
  let n := (g 0).rep
  have pm := (mixedWeight_spec M).1.simple_pos (f 0)
  have pn := (mixedWeight_spec N).1.simple_pos (g 0)
  have co : 0 < 1 + φ^2 := by positivity
  have eq := mul_left_cancel₀ co.ne' (a.trans z.symm)
  have scale : mixedWeight M m = Real.sqrt 2 * mixedWeight N n := by
    apply (sq_eq_sq₀ pm.le (mul_nonneg (Real.sqrt_nonneg _) pn.le)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact eq
  have dim := Frobenius.Local.dim_sum (mixedWeight_spec N).1 N.semisimple
    (i.rep.obj.toFunctor.obj m)
  rw [← g.sum_comp, Fin.sum_univ_four] at dim
  simp only [← (N.semisimple (i.rep.obj.toFunctor.obj m)).finrank_simple_swap ℂ] at dim
  apply mul_right_cancel₀ pm.ne'
  rw [← eval, ← dim, b, c, s]
  obtain ⟨p, q⟩ := H.equal_pairs (M := M) (N := N) f hf g hg i.rep
  have pe : P i 3 = P i 0 := p.symm
  have qe : P i 2 = P i 1 := q.symm

  change (P i 0 : ℝ) * mixedWeight N n +
      (P i 1 : ℝ) * (φ * mixedWeight N n) +
      (P i 2 : ℝ) * (φ * mixedWeight N n) +
      (P i 3 : ℝ) * mixedWeight N n =
    Real.sqrt 2 * ((P i 0 : ℝ) + P i 1 * φ) * mixedWeight M m
  rw [scale, pe, qe]
  linear_combination -(P i 0 + (P i 1 : ℝ) * φ) * mixedWeight N n * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

end CatLib.MoritaClassification.HeckeRules
