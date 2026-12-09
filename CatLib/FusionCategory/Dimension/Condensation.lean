module

public import CatLib.TensorCategory.Condensation.Fusion
public import CatLib.FusionCategory.Dimension.ModuleCategory
public import CatLib.FusionCategory.Dimension.TensorAdjunction

/-! # FP dimension under condensation

For a connected étale algebra in a split braided fusion category, the carrier
and module FP dimensions are positive eigenfunctions for the same indecomposable
action. Evaluating at the regular module fixes their ratio. The free-forgetful
adjunction then gives the quotient formula for global dimensions (DMNO, §3.3).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

/-- If each simple `j` is a quotient of some `X ⊙ i` for every simple `i`,
the semisimple action has a single indecomposable component. -/
theorem indecomposable_of_simple_quotients {C M : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Abelian M] [MonoidalLeftAction C M] (ss : ∀ Y : M, IsFiniteSemisimple Y)
    (reach : ∀ i j : SimpleClass M, ∃ (X : C) (f : X ⊙ₗ i.rep ⟶ j.rep), Epi f) :
    IsIndecomposableSemisimpleAction (C := C) (M := M) := by
  intro S ⟨i, hi⟩ closed j
  obtain ⟨X, f, epi⟩ := reach i j
  obtain ⟨n, v, ⟨e⟩⟩ := (ss (X ⊙ₗ i.rep)).exists_rep_decomposition
  by_contra hj
  have z : e.inv ≫ f = 0 := by
    apply biproduct.hom_ext'
    intro l
    rw [comp_zero]
    by_contra nz
    let := isIso_of_hom_simple nz
    have eq : v l = j := by
      simpa using SimpleClass.of_eq_iff.mpr ⟨asIso (biproduct.ι _ l ≫ e.inv ≫ f)⟩
    exact hj (eq ▸ closed i hi X n v ⟨e⟩ l)
  apply id_nonzero j.rep
  apply (cancel_epi (e.inv ≫ f)).mp
  simp [z]

namespace RightModules
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [BraidedCategory C] (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)
local notation "F" => Monad.free (rightModuleMonad A)
local notation "U" => Monad.forget (rightModuleMonad A)
include h

omit [IsAlgClosed k] in
/-- The action of `C` on `C_A` is indecomposable. For simple `M,N`, take
a free cover of `N ⊗_A Mᘁ` and evaluate its tensor product with `M` onto `N`. -/
theorem indecomposable : IsIndecomposableSemisimpleAction (C := C) (M := RightModules A) := by
  let := h.1.1
  let := rigid k A h.1.2
  let := fusion k A h
  apply indecomposable_of_simple_quotients (semisimple_of_fusion k h.1.2)
  intro i j
  let P := j.rep ⊗ (i.repᘁ : RightModules A)
  let p := (nonempty_freeRetract h.1.2 P).some
  let : Epi p.r := by infer_instance
  let : Epi (p.r ▷ i.rep) := (tensorRight i.rep).map_epi p.r
  let : Simple (𝟙_ (RightModules A)) := simple_unit k A h
  let : Epi (ε_ i.rep (i.repᘁ)) := (coevaluation_mono_evaluation_epi _ _ (id_nonzero i.rep)).2
  let : Epi (j.rep ◁ ε_ i.rep (i.repᘁ)) := (tensorLeft j.rep).map_epi _
  let f := (freeTensorIso A P.A i.rep).hom ≫ p.r ▷ i.rep ≫ (α_ j.rep (i.repᘁ) i.rep).hom ≫
    j.rep ◁ ε_ i.rep (i.repᘁ) ≫ (ρ_ j.rep).hom
  exact ⟨P.A, f, by dsimp only [f]; infer_instance⟩

/-- The ambient dimension of the carrier satisfies
`FPdim_C(UM) = FPdim_C(A) · FPdim_{C_A}(M)`. -/
theorem fpDim_carrier (M : RightModules A) :
    letI := fusion k A h
    fusionFPDim k M.A = fusionFPDim k A * fusionFPDim k M := by
  let := h.1.1
  let := rigid k A h.1.2
  let := fusion k A h
  let := FiniteAbelianCategory.finite_simples (k := k) (C := RightModules A)
  let := Fintype.ofFinite (SimpleClass (RightModules A))
  let := Nonempty.intro (fusionUnitClass (C := RightModules A) k)
  have ambient : IsModuleFPDimension (C := C) k (fun N : RightModules A => fusionFPDim k N.A) := {
    simple_pos i := fusionFPDim_pos_of_nonzero k _ (by
      intro z
      apply id_nonzero i.rep
      apply (U).map_injective
      rw [(U).map_id, (U).map_zero]
      exact (IsZero.iff_id_eq_zero _).mp z)
    sum e := fusionFPDim_of_decomposition k ((U).mapIso e ≪≫ (U).mapBiproduct _)
    action X N := fusionFPDim_tensor k X N.A }
  have intrinsic : IsModuleFPDimension (C := C) k (fun N : RightModules A => fusionFPDim k N) := {
    simple_pos := fusionFPDim_rep_pos k
    sum := fusionFPDim_of_decomposition k
    action X N := by
      rw [fusionFPDim_iso k (freeTensorIso A X N), fusionFPDim_tensor,
        fusionFPDim_map k (F) (freeTensoratorIso A) (freeTensorUnitIso A)] }
  obtain ⟨c, _, eq⟩ := intrinsic.proportional ambient (indecomposable k A h) (semisimple_of_fusion k h.1.2)
  have unit := eq (𝟙_ (RightModules A))
  change fusionFPDim k A = c * fusionFPDim k (𝟙_ (RightModules A)) at unit
  rw [fusionFPDim_unit, mul_one] at unit
  exact unit.symm ▸ eq M

/-- The category of right modules has `FPdim(C_A) = FPdim(C) / FPdim(A)`. -/
theorem globalFPDim :
    letI := fusion k A h
    fusionGlobalFPDim (C := RightModules A) k = fusionGlobalFPDim (C := C) k / fusionFPDim k A := by
  let := h.1.1
  let := rigid k A h.1.2
  let := fusion k A h
  let := FiniteAbelianCategory.finite_simples (k := k) (C := RightModules A)
  let := Fintype.ofFinite (SimpleClass (RightModules A))
  have nz : fusionFPDim k A ≠ 0 := by
    by_contra z
    have : IsZero A := by
      by_contra n; exact (fusionFPDim_pos_of_nonzero k A n).ne' z
    have end0 : Module.finrank k (𝟙_ C ⟶ A) = 0 := by
      let : Subsingleton (𝟙_ C ⟶ A) := ⟨fun f g => this.eq_of_tgt f g⟩
      exact Module.finrank_zero_of_subsingleton
    exact Nat.zero_ne_one (end0.symm.trans h.2)
  apply (eq_div_iff nz).mpr
  rw [fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass (RightModules A))),
    fusionGlobalFPDim_adjoint_sum k (rightModuleMonad A).adj, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  change fusionFPDim k j.rep ^ 2 * fusionFPDim k A = fusionFPDim k j.rep * fusionFPDim k j.rep.A
  rw [fpDim_carrier k A h]
  ring

end RightModules

/-- A Lagrangian algebra is connected étale and attains the dimension
bound `FPdim_C(A)² = FPdim(C)` in a nondegenerate braided fusion category. -/
def IsLagrangianAlgebra (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (A : C) [MonObj A] : Prop :=
  IsConnectedEtaleAlgebraObject k A ∧ fusionFPDim k A ^ 2 = fusionGlobalFPDim (C := C) k

/-- A connected étale algebra is Lagrangian exactly when the dimension of its
carrier equals the global FP dimension of its whole category of right modules. -/
theorem isLagrangianAlgebra_iff_module_dimension (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C] (A : C) [MonObj A]
    (h : IsConnectedEtaleAlgebraObject k A) :
    letI := RightModules.fusion k A h
    IsLagrangianAlgebra k A ↔ fusionGlobalFPDim (C := RightModules A) k = fusionFPDim k A := by
  let := RightModules.fusion k A h
  rw [RightModules.globalFPDim k A h]
  have pos : 0 < fusionFPDim k A := fusionFPDim_pos_of_nonzero k A (by
    intro z
    let : Subsingleton (𝟙_ C ⟶ A) := ⟨fun f g => z.eq_of_tgt f g⟩
    exact Nat.zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans h.2))
  rw [div_eq_iff pos.ne']
  simp only [IsLagrangianAlgebra, h, true_and, sq, eq_comm]
end CatLib
