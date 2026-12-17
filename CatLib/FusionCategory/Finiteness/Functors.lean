/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:38:51 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SimpleComponentIso
public import CatLib.FusionCategory.Dimension.Gap
public import CatLib.FusionCategory.Dimension.RegularHom

/-! # Finiteness of underlying functors and restriction matrices

For a tensor functor `F : C ⥤ D`, the column of `Xᵢ` in the restriction
matrix has entries at most `⌊FPdim(Xᵢ)⌋`. Equal matrices determine a natural
isomorphism of the underlying functors. Monoidal compatibility of the
isomorphism is a separate question. See Etingof, Nikshych and Ostrik,
*On fusion categories*, §7.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]

/-- Two finite semisimple objects with the same simple Hom dimensions
are isomorphic. This works even when `End(S) ≠ k`. -/
def IsFiniteSemisimple.isoOfHomDimensions [Abelian C] [Linear k C] [LocallyFinite k C]
    [Finite (SimpleClass C)] {X Y : C} (hX : IsFiniteSemisimple X) (hY : IsFiniteSemisimple Y)
    (h : ∀ s : SimpleClass C, Module.finrank k (s.rep ⟶ X) = Module.finrank k (s.rep ⟶ Y)) :
    X ≅ Y := by
  let m (s : SimpleClass C) := Module.finrank k (s.rep ⟶ X) / Module.finrank k (s.rep ⟶ s.rep)
  have e (s : SimpleClass C) : Module.finrank k (s.rep ⟶ X) =
      m s * Module.finrank k (s.rep ⟶ s.rep) := (Nat.div_mul_cancel (hX.end_finrank_dvd k s)).symm
  exact hX.isoSimpleBiproduct k m e ≪≫
    (hY.isoSimpleBiproduct k m fun s => (h s).symm.trans (e s)).symm

variable [IsAlgClosed k] [FusionCategory k C] [FusionCategory k D]

/-- The multiplicity of any simple summand is bounded by `FPdim(X)`. -/
theorem multiplicity_le_fpDim (X : C) (j : SimpleClass C) :
    (Module.finrank k (j.rep ⟶ X) : ℝ) ≤ fusionFPDim k X := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  rw [fusionFPDim_sum_simples]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i : SimpleClass C =>
    (Module.finrank k (i.rep ⟶ X) : ℝ) * fusionFPDim k i.rep)
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (fusionFPDim_rep_pos k i).le) (Finset.mem_univ j))
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_fusionFPDim_of_nonzero k j.rep
    (fun h => id_nonzero j.rep (h.eq_of_src _ _)))

/-- The matrix `mᵢⱼ = dim Hom(Yⱼ,F(Xᵢ))` has entries in finite intervals. -/
def tensorFunctorMultiplicities (F : C ⥤ D) [F.Additive] [F.Monoidal] :
    (i : SimpleClass C) → SimpleClass D → Fin (⌊fusionFPDim k i.rep⌋₊ + 1) :=
  fun i j => ⟨Module.finrank k (j.rep ⟶ F.obj i.rep), by
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    exact (multiplicity_le_fpDim k _ _).trans_eq (fusionFPDim_map k F
      (fun X Y => (Functor.Monoidal.μIso F X Y).symm) (Functor.Monoidal.εIso F).symm _)⟩

/-- An equality of restriction matrices gives an explicit linear natural
isomorphism `F ≅ G` on the whole category. -/
def isoOfTensorFunctorMultiplicities (F G : C ⥤ D) [F.Additive] [G.Additive] [F.Monoidal]
    [G.Monoidal] [F.Linear k] [G.Linear k]
    (eq : tensorFunctorMultiplicities k F = tensorFunctorMultiplicities k G) : F ≅ G := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
  let ss := IsMultifusionCategory.semisimple (k := k) (C := D)
  exact Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) F G fun i =>
      IsFiniteSemisimple.isoOfHomDimensions k (ss _) (ss _) fun j =>
        congrArg Fin.val (congrFun (congrFun eq i) j)

/-- Any family of tensor functors contains a finite subfamily representing
every underlying linear functor up to natural isomorphism. -/
theorem finite_underlying_tensorFunctors {A : Type*} (F : A → C ⥤ D)
    [∀ a, (F a).Additive] [∀ a, (F a).Monoidal] [∀ a, (F a).Linear k] :
    ∃ s : Finset A, ∀ a, ∃ b ∈ s, Nonempty (F a ≅ F b) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
  let M := fun a => tensorFunctorMultiplicities k (F a)
  let t := Set.range M
  let := Fintype.ofFinite t
  choose r hr using fun x : t => x.property
  refine ⟨Finset.univ.image r, fun a => ?_⟩
  let x : t := ⟨M a, a, rfl⟩
  exact ⟨r x, Finset.mem_image_of_mem _ (Finset.mem_univ x),
    ⟨isoOfTensorFunctorMultiplicities k _ _ (hr x).symm⟩⟩

end CatLib
