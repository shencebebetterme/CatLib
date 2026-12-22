/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:01:57 +08:00
-/
module

public import CatLib.LinearAlgebra.RootedGraph.Bipartite
public import CatLib.FusionCategory.Dimension.ModuleCategory
public import CatLib.FusionCategory.Dimension.SmallIndex
public import CatLib.TensorCategory.Module.FusionInternalHom
public import CatLib.CategoryTheory.Abelian.ProjectiveDecomposition

/-! # Principal graphs from semisimple module categories

The two steps in the graph are the orbit functor and its right adjoint.
Their composite acts on the even category by tensoring with the internal
endomorphism object of the distinguished module object.
-/

@[expose] public section
noncomputable section
namespace CatLib.PrincipalGraph
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Finset ModuleInternalHom
open scoped Classical MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable (k : Type) [Field k] [IsAlgClosed k] {C M : Type*} [Category.{0} C]
  [FusionCategory k C] [Category.{0} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [LinearModuleCategory C M k]

def edges (m : M) (i : SimpleClass C) (j : SimpleClass M) : ℕ :=
  Module.finrank k (i.rep ⊙ₗ m ⟶ j.rep)

abbrev canonical (C : Type*) [Category.{0} C] [FusionCategory k C] [MonoidalLeftAction C M]
    (m : M) : C := fusionObject (C:=C) k m m

variable (m : M)
local notation "H" => fusionObject (C:=C) k m
local notation "h" => fusionWitness (C:=C) k m

theorem odd_sum [Fintype (SimpleClass C)] (j : SimpleClass M) :
    ∑ i : SimpleClass C, (edges k m i j : ℝ) * fusionFPDim k i.rep =
      fusionFPDim k (H j.rep) := by
  let : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  rw [fusionFPDim_sum_simples k (H j.rep)]
  exact sum_congr rfl fun i _ => by rw [(actingHomLinearEquiv k (h j.rep) i.rep).finrank_eq]; rfl

variable [Fintype (SimpleClass M)] (ss : ∀ Y : M, IsFiniteSemisimple Y)
include ss

theorem weighted_sum (F : M ⥤ C) [F.Additive] (U : M) :
    ∑ j : SimpleClass M, (Module.finrank k (U ⟶ j.rep) : ℝ) * fusionFPDim k (F.obj j.rep) =
      fusionFPDim k (F.obj U) := by
  obtain ⟨n,V,p,⟨e⟩⟩ := ss U
  let (i : Fin n) : Simple (V i) := p i
  have cnt (j : SimpleClass M) : Module.finrank k (U ⟶ j.rep) =
      ∑ i : Fin n, if SimpleClass.of (V i) = j then 1 else 0 := by
    rw [((Linear.homCongr k e (Iso.refl j.rep)).trans (biproductHomLinearEquiv k V j.rep)).finrank_eq,
      Module.finrank_pi_fintype]
    apply sum_congr rfl
    intro i _
    rw [finrank_hom_simple_simple k,← SimpleClass.of_eq_iff,SimpleClass.of_rep]
  rw [fusionFPDim_of_decomposition k (F.mapIso e ≪≫ F.mapBiproduct V)]
  simp_rw [cnt,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,mem_univ,ite_true]
  exact fusionFPDim_iso k (F.mapIso (SimpleClass.repOfIso (V i)))

theorem even_sum (i : SimpleClass C) :
    ∑ j : SimpleClass M, (edges k m i j : ℝ) * fusionFPDim k (H j.rep) =
      fusionFPDim k i.rep * fusionFPDim k (canonical k C m) :=
  (weighted_sum k ss (ModuleInternalHom.functor h) (i.rep ⊙ₗ m)).trans
    ((fusionFPDim_iso k (ModuleInternalHom.lineator h i.rep m).symm).trans
      (fusionFPDim_tensor ..))

theorem index {G : RootedGraph} (B : G.Bipartite (edges k (C:=C) m)) :
    (fusionFPDim k (canonical k C m) : ℂ) = G.index := by
  let := SimpleClass.fintype k C
  let : Nonempty (SimpleClass C) := ⟨fusionUnitClass k⟩
  exact B.index_eq (fun i => fusionFPDim_rep_pos k i) (even_sum k m ss) (odd_sum k m)

open scoped ComplexConjugate

omit ss in
theorem conjugate_nonneg {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    {a : ℝ} {d : I → ℝ} {w : J → ℝ} (N : I → J → ℕ)
    (pos : ∀ i, 0 < d i)
    (e : ∀ i, ∑ j, (N i j : ℝ) * w j = d i * a)
    (o : ∀ j, ∑ i, (N i j : ℝ) * d i = w j)
    (σ : CyclotomicMean.Aut) : ∃ t : ℝ, 0 ≤ t ∧ σ (a:ℂ) = (t:ℂ) := by
  let D i := σ (d i : ℂ)
  let W j := σ (w j : ℂ)
  have de (i) : D i * σ (a:ℂ) = ∑ j, (N i j : ℂ) * W j := by
    simpa [D,W] using congrArg (fun x : ℝ => σ (x:ℂ)) (e i).symm
  have wo (j) : ∑ i, (N i j : ℂ) * conj (D i) = conj (W j) := by
    simpa [D,W] using congrArg (fun x : ℝ => conj (σ (x:ℂ))) (o j)
  have nz : 0 < ∑ i, ‖D i‖ ^ 2 := by
    apply sum_pos _ univ_nonempty
    intro i _
    exact pow_pos (norm_pos_iff.mpr (by simp [D,(pos i).ne'])) _
  refine ⟨(∑ j, ‖W j‖ ^ 2)/(∑ i, ‖D i‖ ^ 2), by positivity, ?_⟩
  rw [Complex.ofReal_div,eq_div_iff (by exact_mod_cast nz.ne')]
  simp only [Complex.ofReal_sum,← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rw [mul_sum]
  calc
    _ = ∑ i, ∑ j, ((N i j : ℂ) * conj (D i)) * W j := by
      apply sum_congr rfl
      intro i _
      rw [show σ (a:ℂ) * (conj (D i) * D i) = conj (D i) * (D i * σ (a:ℂ)) by ring,
        de,mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [sum_comm]; simp_rw [← sum_mul,wo]

/-- Theorem 1.0.8 from the internal endomorphism object alone. -/
theorem small_canonical [CharZero k] (lo : 4 < fusionFPDim k (canonical k C m))
    (hi : fusionFPDim k (canonical k C m) ≤ 4 + 10/33) :
    fusionFPDim k (canonical k C m) = 3 + 2 * Real.cos (2*Real.pi/7) ∨
      fusionFPDim k (canonical k C m) = (5+Real.sqrt 13)/2 := by
  let := SimpleClass.fintype k C
  let : Nonempty (SimpleClass C) := ⟨fusionUnitClass k⟩
  apply CyclotomicMean.small_index (FusionCategory.fp_cyclotomic k _) _ lo hi
  intro σ
  obtain ⟨t,p,u⟩ := conjugate_nonneg (edges k (C:=C) m) (fun i => fusionFPDim_rep_pos k i)
    (even_sum k m ss) (odd_sum k m) σ
  have b := FusionCategory.fp_house k (canonical k C m) σ
  rw [u,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p] at b
  exact ⟨t,p,b,u⟩

end CatLib.PrincipalGraph
