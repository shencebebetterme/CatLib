module

public import CatLib.TensorCategory.Equivariantization.Fusion
public import CatLib.FusionCategory.Dimension.ModuleCategory
public import CatLib.FusionCategory.Dimension.TensorAdjunction

/-! # Frobenius–Perron dimension of equivariantization

The tensor functors `T g` and `U : Cᴳ ⥤ C` preserve FP dimension. The
orbit sum therefore has dimension `FPdim(Ind X) = |G| * FPdim(X)`.
Applying Frobenius reciprocity to the regular objects gives the global
formula `FPdim(Cᴳ) = |G| * FPdim(C)`. See EGNO, *Tensor Categories*, §4.15.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits CategoricalGroupAction

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- FP dimension of a biproduct indexed by any finite type, independently of its universe. -/
theorem fusionFPDim_biproduct {J : Type*} [Fintype J] (V : J → C) :
    fusionFPDim k (⨁ V) = ∑ j, fusionFPDim k (V j) := by
  let e := (Fintype.equivFin J).symm
  let t : (⨁ (V ∘ e)) ≅ ⨁ V := biproduct.whiskerEquiv e fun _ => Iso.refl _
  rw [fusionFPDim_of_decomposition k t.symm]
  exact e.sum_comp (fun j => fusionFPDim k (V j))

namespace EquivariantObject
variable {G : Type*} [Group G] [CategoricalGroupAction G C] [TensorGroupAction k G C]

/-- Each tensor autoequivalence `T g` preserves the FP dimension of every object. -/
theorem fpDim_act (g : G) (X : C) : fusionFPDim k ((act C g).obj X) = fusionFPDim k X :=
  fusionFPDim_map k (act C g) (fun A B => (Functor.Monoidal.μIso _ A B).symm)
    (Functor.Monoidal.εIso _).symm X

section
variable (G : Type*) [Group G] [Fintype G] [CategoricalGroupAction G C] [TensorGroupAction k G C]

/-- Even in modular characteristic, the carrier of `Ind X` has FP dimension `|G| * FPdim X`. -/
theorem fpDim_induction_obj (X : C) :
    fusionFPDim k ((induction G C).obj X).obj = Fintype.card G * fusionFPDim k X := by
  change fusionFPDim k (⨁ orbit G X) = _
  rw [fusionFPDim_biproduct]
  simp only [orbit, fpDim_act, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end

variable [Fintype G] [NeZero (Fintype.card G : k)]

/-- The FP dimension of an equivariant object equals that of its carrier. -/
theorem fpDim_forget (Y : EquivariantObject G C) : fusionFPDim k Y.obj = fusionFPDim k Y :=
  fusionFPDim_map k (forget G C) (fun A B => (Functor.Monoidal.μIso _ A B).symm)
    (Functor.Monoidal.εIso _).symm Y

/-- The induction functor multiplies FP dimensions by `|G|`. -/
theorem fpDim_induction (G : Type*) [Group G] [Fintype G] [CategoricalGroupAction G C]
    [TensorGroupAction k G C] [NeZero (Fintype.card G : k)] (X : C) :
    fusionFPDim k ((induction G C).obj X) = Fintype.card G * fusionFPDim k X := by
  rw [← fpDim_forget, fpDim_induction_obj]

/-- The equivariantization formula `FPdim(Cᴳ) = |G| * FPdim(C)`. -/
theorem globalFPDim (G C : Type*) [Group G] [Fintype G] [Category* C] [FusionCategory k C]
    [CategoricalGroupAction G C] [TensorGroupAction k G C] [NeZero (Fintype.card G : k)] :
    fusionGlobalFPDim (C := EquivariantObject G C) k =
      Fintype.card G * fusionGlobalFPDim (C := C) k := by
  let := SimpleClass.fintype k C
  rw [fusionGlobalFPDim_adjoint_sum k (coinductionAdjunction G C),
    fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [fpDim_induction]
  change _ = (Fintype.card G : ℝ) * (fusionFPDim k i.rep) ^ 2
  ring

end EquivariantObject
end CatLib
