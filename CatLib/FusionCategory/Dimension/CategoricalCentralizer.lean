/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:27:39 +08:00
-/
module

public import CatLib.FusionCategory.CentralizerTest
public import CatLib.Modular.NormalizedSymmetry
public import CatLib.FusionCategory.MugerIntersection
public import CatLib.TensorCategory.Pivotal.PairingNorm

/-! # Categorical dimensions of centralizers (EGNO 8.21.1)

The weighted sum of a subcategory's normalized S-column detects its centralizer.
Symmetry of the normalized S-matrix gives the cross-multiplied dimension formula
even when a categorical dimension vanishes in positive characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses

open CategoryTheory MonoidalCategory FusionCenter BraidedFusionTrace
open scoped Classical
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- The categorical dimension is the sum of the squared norms of the supported simples. -/
def categoricalDim (S : ClosedSimpleClasses k C) : k := by
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  exact ∑ i : S.Label, squaredNormOfIso k (simpleDoubleDualIso k i.val)

variable (S : ClosedSimpleClasses k C) [Fintype (SimpleClass C)]

theorem categoricalDim_eq_sum (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    S.categoricalDim = ∑ i : S.Label, squaredNormOfIso k (s i.val) := by
  unfold categoricalDim
  exact Finset.sum_congr (by ext; simp) fun i _ => squaredNormOfIso_independent k _ _

/-- Agreement with the intrinsic dimension computed in the full fusion subcategory. -/
theorem categoricalDim_eq_intrinsic (s : ∀ i : SimpleClass S.Category,
    i.rep ≅ (doubleDual S.Category).obj i.rep) :
    S.categoricalDim = categoricalDimOfIso k s := by
  let := S.fusionCategory
  let t := simpleDoubleDualIso (C := C) k
  obtain ⟨ψ, -⟩ := exists_natIso_extending_simples k (F := doubleDual C) t
  rw [S.categoricalDim_eq_sum t]
  let := FiniteAbelianCategory.finite_simples (C := S.Category) (k := k)
  let := Fintype.ofFinite (SimpleClass S.Category)
  unfold categoricalDimOfIso
  symm
  refine Fintype.sum_equiv S.simpleEquiv _ _ fun i => ?_
  let F : S.Category ⥤ C := S.property.ι
  let : Simple (F.obj i.rep) := S.simple_underlying i.rep
  have h := squaredNormOfIso_map k F (s i) (ψ.app (F.obj i.rep))
  exact h.symm.trans (squaredNormOfIso_congr k (S.underlyingRepIso i)
    (t _) (ψ.app (F.obj i.rep))).symm

variable {k' : Type*} [Field k'] [IsAlgClosed k'] {D : Type*} [Category* D] [BraidedFusionCategory k' D]

section Braided
variable (A B : ClosedSimpleClasses k' D) [Fintype (SimpleClass D)]
local notation "Sub" => ClosedSimpleClasses k' D

omit [Fintype (SimpleClass D)] in
private theorem centralizer_mem (i : SimpleClass D) :
    B.centralizer.mem i ↔ ∀ U : B.Category, Centralizes U.obj i.rep :=
  ⟨fun h U => (h U.obj U.property).symm, fun h U hU => (h ⟨U,hU⟩).symm⟩

/-- Indicator form of the weighted column sum, including when the dimension is zero. -/
theorem weightedColumn_eq_ite (ψ : 𝟭 D ≅ doubleDual D) (i : SimpleClass D) :
    B.weightedColumn ψ i.rep = if B.centralizer.mem i then B.categoricalDim else 0 := by
  split_ifs with h
  · have t := (centralizer_mem B i).mp h
    rw [B.categoricalDim_eq_sum (fun j => ψ.app j.rep)]
    apply Finset.sum_congr rfl
    intro j _
    rw [normalizedS_eq_one_of_centralizes ψ j.val.rep i.rep (t (B.labelObject j)), mul_one]
  · exact B.weightedColumn_eq_zero_of_not_centralizes ψ ((centralizer_mem B i).not.mp h)

/-- Weighting one column sum by the simples of a second subcategory computes the
product of the intersection dimension and the column subcategory's dimension. -/
theorem sum_weightedColumn (ψ : 𝟭 D ≅ doubleDual D) :
    ∑ i : A.Label, squaredNormOfIso k' (ψ.app i.val.rep) * B.weightedColumn ψ i.val.rep =
      (A ⊓ B.centralizer).categoricalDim * B.categoricalDim := by
  have fact (i : A.Label) : squaredNormOfIso k' (ψ.app i.val.rep) * B.weightedColumn ψ i.val.rep =
      (if B.centralizer.mem i.val then squaredNormOfIso k' (ψ.app i.val.rep) else 0) * B.categoricalDim := by
    rw [B.weightedColumn_eq_ite]; split_ifs <;> simp
  simp_rw [fact]
  rw [← Finset.sum_mul, (A ⊓ B.centralizer).categoricalDim_eq_sum (fun j => ψ.app j.rep)]
  apply congrArg (· * B.categoricalDim)
  let e : {i : A.Label // B.centralizer.mem i.val} ≃ (A ⊓ B.centralizer).Label := {
    toFun := fun i => ⟨i.val.val, i.val.property, i.property⟩
    invFun := fun i => ⟨⟨i.val,i.property.1⟩,i.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp : ∀ i : A.Label, i ∈ Finset.univ.filter (fun i : A.Label => B.centralizer.mem i.val) ↔ B.centralizer.mem i.val) _).trans
    (Fintype.sum_equiv e _ _ fun _ => rfl)

/-- In characteristic zero a nonempty fusion subcategory has nonzero categorical dimension. -/
theorem categoricalDim_ne_zero [CharZero k'] : B.categoricalDim ≠ 0 := by
  obtain ⟨ψ, -⟩ := exists_natIso_extending_simples k' (F := doubleDual D) (simpleDoubleDualIso k')
  rw [B.categoricalDim_eq_sum (fun j => ψ.app j.rep)]
  exact B.sum_squaredNorm_label_ne_zero ψ

/-- EGNO (8.80). The dimension here is the sum of squared norms, in the base field. -/
theorem categoricalDim_inf_centralizer_mul :
    (A ⊓ B.centralizer).categoricalDim * B.categoricalDim =
      (B ⊓ A.centralizer).categoricalDim * A.categoricalDim := by
  obtain ⟨ψ, -⟩ := exists_natIso_extending_simples k' (F := doubleDual D) (simpleDoubleDualIso k')
  rw [← sum_weightedColumn A B ψ, ← sum_weightedColumn B A ψ]
  simp_rw [weightedColumn, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [normalizedS_comm k' ψ j.val.rep i.val.rep]
  ring

/-- EGNO (8.81), for a possibly degenerate braiding. -/
theorem categoricalDim_mul_centralizer :
    A.categoricalDim * A.centralizer.categoricalDim =
      (⊤ : Sub).categoricalDim * (A ⊓ (⊤ : Sub).centralizer).categoricalDim := by
  simpa only [top_inf_eq, mul_comm] using categoricalDim_inf_centralizer_mul (⊤ : Sub) A

/-- In a nondegenerate ambient category the centralizer has complementary dimension. -/
theorem categoricalDim_mul_eq_sup_mul_inf_of_nondegenerate [CharZero k'] (nd : IsMugerNondegenerate D) :
    A.categoricalDim * B.categoricalDim = (A ⊔ B).categoricalDim * (A ⊓ B).categoricalDim := by
  have complement (S : Sub) := S.categoricalDim_mul_centralizer
  simp only [(isMugerNondegenerate_iff_centralizer_top k').mp nd,
    inf_eq_right.mpr (trivial_le _)] at complement
  have cross := categoricalDim_inf_centralizer_mul A.centralizer B
  rw [A.doubleCentralizer_of_ambient_nondegenerate nd, ← centralizer_sup, inf_comm B A] at cross
  apply mul_right_cancel₀ A.centralizer.categoricalDim_ne_zero
  linear_combination B.categoricalDim * (complement A - complement (A ⊔ B)) +
    (A ⊔ B).categoricalDim * cross

end Braided
end CatLib.ClosedSimpleClasses
