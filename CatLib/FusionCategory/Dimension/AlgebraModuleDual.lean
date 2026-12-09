module

public import CatLib.FusionCategory.AlgebraModuleDual
public import CatLib.FusionCategory.Dimension.DualAction
public import CatLib.FusionCategory.Dimension.TensorAdjunction

/-! # Dimension of the dual of an algebra module category

Evaluation on the regular module sends a module endofunctor to its underlying
bimodule. The free bimodule on `X` has carrier `A ⊗ (X ⊗ A)`. These adjoints
both multiply object dimensions by `FPdim(A)`, so the global FP dimensions agree.
See EGNO, *Tensor Categories*, §7.16.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C] (A : Mon C)
local notation "RMod" => RightModules A.X
local notation "D" => DualModuleCategory C RMod k
local notation "U" => Monad.forget (rightModuleMonad A.X)
local notation "T" => leftActionMonad RMod A.X

/-- Evaluation and forgetting both actions sends `F` to the carrier of `F(A_A)`. -/
abbrev algebraCarrier : D ⥤ C := (algebraPresentation k A).functor ⋙ (T).forget ⋙ U

/-- The left adjoint to evaluation at `A_A` is the free bimodule construction. -/
def algebraFreeAdjunction :
    ((rightModuleMonad A.X).free ⋙ (T).free) ⋙ (algebraPresentation k A).inverse ⊣ algebraCarrier k A :=
  ((rightModuleMonad A.X).adj.comp (T).adj).comp (algebraPresentation k A).symm.toAdjunction

variable [ne : Nonempty (SimpleClass (RightModules A.X))] (sep : IsSeparableAlgebraObject A.X)
  (irr : IsIndecomposableSemisimpleAction (C := C) (M := RightModules A.X))
include ne sep irr

private theorem algebraDim_pos : 0 < fusionFPDim k A.X := by
  let := algebraModuleFusion k A sep irr
  let := (algebraModuleFusion k A sep irr).rigid
  apply fusionFPDim_pos_of_nonzero
  intro z
  let F := algebraCarrier k A
  have : Simple (𝟙_ D) := FusionCategory.simpleUnit (C := D) k
  apply id_nonzero (𝟙_ D)
  apply F.map_injective
  rw [F.map_id, F.map_zero]
  exact (IsZero.iff_id_eq_zero _).mp z

/-- Evaluating on any module gives
`FPdim_C(UF(m)) = FPdim_D(F) · FPdim_C(Um)`. -/
theorem fpDim_evaluation (F : D) (m : RMod) :
    letI := algebraModuleFusion k A sep irr
    letI := (algebraModuleFusion k A sep irr).rigid
    fusionFPDim k (F.unmop.obj.toFunctor.obj m).A = fusionFPDim k F * fusionFPDim k m.A := by
  let := algebraModuleFusion k A sep irr
  let := (algebraModuleFusion k A sep irr).rigid
  let := RightModules.finiteAbelian_of_separable k A.X sep
  let := FiniteAbelianCategory.finite_simples (C := RMod) (k := k)
  let := Fintype.ofFinite (SimpleClass RMod)
  let d (m : RMod) := fusionFPDim k m.A
  have hd : IsModuleFPDimension (C := C) k d := {
    simple_pos i := fusionFPDim_pos_of_nonzero k _ (by
      intro z
      apply id_nonzero i.rep
      apply (U).map_injective
      rw [(U).map_id, (U).map_zero]
      exact (IsZero.iff_id_eq_zero _).mp z)
    sum e := fusionFPDim_of_decomposition k ((U).mapIso e ≪≫ (U).mapBiproduct _)
    action X N := fusionFPDim_tensor k X N.A }
  let V := algebraCarrier k A
  let a := fusionFPDim k A.X
  have nz : a ≠ 0 := (algebraDim_pos k A sep irr).ne'
  let w (G : D) := fusionFPDim k (V.obj G) / a
  have scale (G : D) (n : RMod) : d (G.unmop.obj.toFunctor.obj n) = w G * d n := by
    let H := G.unmop.obj.toFunctor
    let : H.Additive := rightExactFunctor_le_additiveFunctor _ _ H G.unmop.property.1
    obtain ⟨c, _, eq⟩ := hd.endofunctor_scale H irr (RightModules.semisimple_of_fusion k sep)
    have base : fusionFPDim k (V.obj G) = c * a := eq (RightModules.regular A.X)
    simpa only [w, base, mul_div_cancel_right₀ c nz] using eq n
  let (G : D) : Projective G := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) G
  obtain ⟨_, _⟩ := exact_of_all_projective V
  let χ := GrothendieckRing.lift w (fun e => congrArg (· / a) (fusionFPDim_iso k (V.mapIso e)))
    (fun S h => by
      have add := congrArg (fusionFPCharacter k) (GrothendieckRing.of_shortExact (S.map V) (h.map_of_exact V))
      simp only [map_add, fusionFPCharacter_of] at add
      exact (congrArg (· / a) add).trans (add_div ..))
    (fun G H => by
      change d (G.unmop.obj.toFunctor.obj (H.unmop.obj.toFunctor.obj (RightModules.regular A.X))) / a = _
      rw [scale, mul_div_assoc]
      rfl)
    (div_self nz)
  have value (G : D) : χ (GrothendieckRing.of G) = w G := GrothendieckRing.lift_of ..
  have positive (i : SimpleClass D) : 0 ≤ χ (GrothendieckRing.of i.rep) := by
    rw [value]
    exact div_nonneg ENNReal.toReal_nonneg (algebraDim_pos k A sep irr).le
  have dim := fusionFPDim_unique k χ positive F
  rw [← dim, value]
  exact scale F m

/-- The dual of a nonzero indecomposable separable algebra module category
has the same global FP dimension as the original fusion category. -/
theorem globalFPDim_algebraModuleDual :
    letI := algebraModuleFusion k A sep irr
    letI := (algebraModuleFusion k A sep irr).rigid
    fusionGlobalFPDim (C := D) k = fusionGlobalFPDim (C := C) k := by
  let := algebraModuleFusion k A sep irr
  let := (algebraModuleFusion k A sep irr).rigid
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := FiniteAbelianCategory.finite_simples (C := D) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  let := Fintype.ofFinite (SimpleClass D)
  let e := algebraPresentation k A
  let V := algebraCarrier k A
  let F := ((rightModuleMonad A.X).free ⋙ (T).free) ⋙ e.inverse
  have adj : F ⊣ V := algebraFreeAdjunction k A
  let := adj.isLeftAdjoint
  let : F.Additive := rightExactFunctor_le_additiveFunctor _ _ F (inferInstanceAs (PreservesFiniteColimits F))
  let : F.Linear k := ModuleAdjunction.leftAdjoint_kLinear k adj
  let a := fusionFPDim k A.X
  have nz : a ≠ 0 := (algebraDim_pos k A sep irr).ne'
  have carrier (G : D) : fusionFPDim k (V.obj G) = fusionFPDim k G * a :=
    fpDim_evaluation k A sep irr G (RightModules.regular A.X)
  have free (X : C) : fusionFPDim k (F.obj X) = a * fusionFPDim k X := by
    let i : V.obj (F.obj X) ≅ A.X ⊗ (X ⊗ A.X) :=
      ((T).forget ⋙ U).mapIso (e.counitIso.app _)
    apply mul_right_cancel₀ nz
    rw [← carrier, fusionFPDim_iso k i, fusionFPDim_tensor, fusionFPDim_tensor, mul_assoc]
  have pairing := fusionFPDim_adjoint_pairing k adj
  simp only [free, carrier] at pairing
  apply mul_left_cancel₀ nz
  rw [fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass D)),
    fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C)), Finset.mul_sum, Finset.mul_sum]
  simpa only [Equiv.refl_apply, sq, mul_assoc, mul_left_comm, mul_comm] using pairing.symm

end CatLib.DualModuleCategory
