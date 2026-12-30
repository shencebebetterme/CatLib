/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 22:24:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.SimpleSupport
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.TensorCategory.Module.Reconstruction

/-! # Frobenius–Perron dimensions in semisimple module categories

The FP dimension of the internal Hom out of a separator supplies positive
weights on the module simples. Its lineator gives the action formula.
On an indecomposable module category the simples at which the ratio of two
weights is maximal form an action-stable set, proving uniqueness up to scale.
We normalize the squared norm to the global FP dimension of the acting
fusion category. See EGNO, *Tensor Categories*, §§3.4 and 7.16.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C M : Type*} [Category* C] [Category* M]

variable (k : Type*) [Field k] [IsAlgClosed k] [FusionCategory k C]

/-- FP dimension is additive over any finite decomposition of an actual object. -/
theorem fusionFPDim_of_decomposition {X : C} {n : ℕ} {V : Fin n → C}
    (e : X ≅ ⨁ V) : fusionFPDim k X = ∑ j, fusionFPDim k (V j) := by
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  rw [fusionFPDim_sum_simples k X]
  simp_rw [show ∀ i : SimpleClass C, Module.finrank k (i.rep ⟶ X) =
    ∑ j, Module.finrank k (i.rep ⟶ V j) from fun i => hom_finrank_map_of_decomposition k e (𝟭 C) i.rep,
    Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => (fusionFPDim_sum_simples k (V j)).symm

/-- Every nonzero object of a split fusion category has strictly positive FP dimension. -/
theorem fusionFPDim_pos_of_nonzero (X : C) (nz : ¬ IsZero X) : 0 < fusionFPDim k X := by
  obtain ⟨n, v, ⟨e⟩⟩ := FusionCenter.exists_rep_decomposition k X
  have hn : n ≠ 0 := by
    rintro rfl
    apply nz
    apply IsZero.of_iso _ e
    rw [IsZero.iff_id_eq_zero]
    exact biproduct.hom_ext _ _ (fun j => j.elim0)
  let := NeZero.mk hn
  rw [fusionFPDim_of_decomposition k e]
  exact Finset.sum_pos (fun j _ => fusionFPDim_rep_pos k (v j)) Finset.univ_nonempty

variable [Abelian M] [MonoidalLeftAction C M]

/-- A positive additive dimension on module objects, before choosing its scale. -/
structure IsModuleFPDimension (d : M → ℝ) : Prop where
  simple_pos (i : SimpleClass M) : 0 < d i.rep
  sum {Y : M} {n : ℕ} {V : Fin n → M} (e : Y ≅ ⨁ V) : d Y = ∑ j, d (V j)
  action (X : C) (Y : M) : d (X ⊙ₗ Y) = fusionFPDim k X * d Y

namespace IsModuleFPDimension
variable {k}
omit [IsAlgClosed k]

theorem scale {d : M → ℝ} (h : IsModuleFPDimension (C := C) k d) {c : ℝ} (hc : 0 < c) :
    IsModuleFPDimension (C := C) k (fun Y => c * d Y) where
  simple_pos i := mul_pos hc (h.simple_pos i)
  sum e := by rw [h.sum e, Finset.mul_sum]
  action X Y := by rw [h.action, mul_left_comm]

/-- A positive module dimension is determined on simple representatives. -/
theorem ext
    {d t : M → ℝ} (hd : IsModuleFPDimension (C := C) k d) (ht : IsModuleFPDimension (C := C) k t)
    (ss : ∀ Y : M, IsFiniteSemisimple Y) (h : ∀ i : SimpleClass M, t i.rep = d i.rep) : t = d := by
  funext Y
  obtain ⟨n, V, hV, ⟨e⟩⟩ := ss Y
  let (j : Fin n) : Simple (V j) := hV j
  let v (j : Fin n) := SimpleClass.of (V j)
  let iso := e ≪≫ biproduct.mapIso (fun j => (SimpleClass.repOfIso (V j)).symm)
  rw [ht.sum iso, hd.sum iso]
  exact Finset.sum_congr rfl fun j _ => h (v j)

/-- Two dimensions are proportional on every object when the module category
is indecomposable. The proof uses the simple summands of actual acted-on objects. -/
theorem proportional [Finite (SimpleClass M)]
    {d t : M → ℝ} (hd : IsModuleFPDimension (C := C) k d) (ht : IsModuleFPDimension (C := C) k t)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M)) (ss : ∀ Y : M, IsFiniteSemisimple Y) :
    ∃ c : ℝ, 0 < c ∧ ∀ Y, t Y = c * d Y := by
  let := Fintype.ofFinite (SimpleClass M)
  cases isEmpty_or_nonempty (SimpleClass M) with
  | inl emp =>
    have eq := hd.ext ht ss fun i => isEmptyElim i
    exact ⟨1,one_pos,fun Y => by rw [eq,one_mul]⟩
  | inr nonempty =>
    obtain ⟨a, _, maximal⟩ := Finset.exists_max_image Finset.univ
      (fun i : SimpleClass M => t i.rep / d i.rep) Finset.univ_nonempty
    let c := t a.rep / d a.rep
    have bound (i : SimpleClass M) : t i.rep ≤ c * d i.rep :=
      (div_le_iff₀ (hd.simple_pos i)).mp (maximal i (Finset.mem_univ _))
    have all := irr {i | t i.rep = c * d i.rep}
      ⟨a, (div_mul_cancel₀ _ (hd.simple_pos a).ne').symm⟩ (by
        intro i hi X n v he j
        obtain ⟨e⟩ := he
        change t i.rep = c * d i.rep at hi
        have total : (∑ p, t (v p).rep) = ∑ p, c * d (v p).rep := by
          rw [← Finset.mul_sum, ← hd.sum e, ← ht.sum e, hd.action, ht.action, hi, mul_left_comm]
        exact (Finset.sum_eq_sum_iff_of_le (fun p _ => bound (v p))).1 total j (Finset.mem_univ _))
    have hc := div_pos (ht.simple_pos a) (hd.simple_pos a)
    exact ⟨c,hc,congrFun ((hd.scale hc).ext ht ss all)⟩

end IsModuleFPDimension

variable [Linear k M] [FiniteAbelianCategory k M] [LinearModuleCategory C M k]

omit [FiniteAbelianCategory k M] in
/-- The internal Hom out of a separator yields a positive additive dimension. -/
theorem internalHom_isModuleFPDimension {m : M} (hm : IsSeparator m) {H : M → C}
    (h : ∀ n, ModuleInternalHom C m n (H n)) :
    IsModuleFPDimension (C := C) k (fun Y => fusionFPDim k (H Y)) where
  simple_pos i := by
    apply fusionFPDim_pos_of_nonzero
    intro z
    let F := ModuleInternalHom.functor h
    let : F.Faithful := ModuleInternalHom.faithful_of_separator h hm
    apply (id_nonzero i.rep)
    apply F.map_injective
    rw [F.map_id, F.map_zero]
    exact (IsZero.iff_id_eq_zero _).mp z
  sum e := fusionFPDim_of_decomposition k
    ((ModuleInternalHom.functor h).mapIso e ≪≫ (ModuleInternalHom.functor h).mapBiproduct _)
  action X Y := (fusionFPDim_iso k (ModuleInternalHom.lineator h X Y).symm).trans (fusionFPDim_tensor ..)

/-- Positive module dimensions exist even for a decomposable action.
Semisimplicity of the module category is unnecessary. -/
theorem exists_moduleFPDimension :
    ∃ w : M → ℝ, IsModuleFPDimension (C := C) k w := by
  obtain ⟨m, _, hm⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  choose H h using fun n : M => ModuleInternalHom.exists_rep (C := C) k m n
  exact ⟨_, internalHom_isModuleFPDimension k hm (H := H) fun n => (h n).some⟩

/-- A nonzero set of simples permits any positive squared norm. -/
theorem exists_normalized_moduleFPDimension [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)]
    {D : ℝ} (hD : 0 < D) :
    ∃ d : M → ℝ, IsModuleFPDimension (C := C) k d ∧
      ∑ i : SimpleClass M, (d i.rep) ^ 2 = D := by
  obtain ⟨w, hw⟩ := exists_moduleFPDimension (C := C) (M := M) k
  let S := ∑ i : SimpleClass M, (w i.rep) ^ 2
  have hS : 0 < S := Finset.sum_pos (fun i _ => sq_pos_of_pos (hw.simple_pos i)) Finset.univ_nonempty
  let c := Real.sqrt (D / S)
  have hc : 0 < c := Real.sqrt_pos.2 (div_pos hD hS)
  let d (Y : M) := c * w Y
  have hd : IsModuleFPDimension (C := C) k d := hw.scale hc
  have norm : ∑ i : SimpleClass M, (d i.rep) ^ 2 = D := by
    simp only [d, mul_pow, ← Finset.mul_sum]
    change Real.sqrt (D / S) ^ 2 * S = D
    rw [Real.sq_sqrt (div_pos hD hS).le, div_mul_cancel₀ _ hS.ne']
  exact ⟨d,hd,norm⟩

/-- The positive dimension of an indecomposable finite semisimple module
category exists and is uniquely determined on all objects by the squared norm
of its simple dimensions and the fusion-category action. -/
theorem existsUnique_moduleFPDimension [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)]
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M)) (ss : ∀ Y : M, IsFiniteSemisimple Y) :
    ∃! d : M → ℝ, IsModuleFPDimension (C := C) k d ∧
      ∑ i : SimpleClass M, (d i.rep) ^ 2 = fusionGlobalFPDim (C := C) k := by
  let D := fusionGlobalFPDim (C := C) k
  have hD : 0 < D := by
    let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
    let := Fintype.ofFinite (SimpleClass C)
    let : Nonempty (SimpleClass C) := ⟨fusionUnitClass (C := C) k⟩
    rw [show D = _ from fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))]
    exact Finset.sum_pos (fun i _ => sq_pos_of_pos (fusionFPDim_rep_pos k i)) Finset.univ_nonempty
  obtain ⟨d,hd,norm⟩ := exists_normalized_moduleFPDimension (C := C) (M := M) k hD
  refine ⟨d, ⟨hd, norm⟩, fun t ⟨ht, nt⟩ => ?_⟩
  obtain ⟨a, ha, eq⟩ := hd.proportional ht irr ss
  have test : a ^ 2 * D = D := by
    simpa only [eq, mul_pow, ← Finset.mul_sum, norm] using nt
  have one : a = 1 := by
    have := (mul_right_cancel₀ hD.ne' : a ^ 2 * D = 1 * D → a ^ 2 = 1) (by simpa using test)
    nlinarith
  funext Y
  simpa [one] using eq Y

end CatLib
