/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:29:35 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.IsingCondense
public import CatLib.FusionCategory.ModularHeight.IsingPairReverse
public import CatLib.FusionCategory.ModularHeight.IsingPairProduct
public import CatLib.FusionCategory.Witt.FermionAnisotropy
public import CatLib.Modular.AlgebraicGaussSums

/-! # Braided equivalence of Ising factors with the same spin twist

The two one-dimensional rows cancel in the Gauss sum. The positive
central charge is therefore the spin twist. At primitive charge the
dimension-four factors are completely anisotropic, so their common Witt
class determines their braided equivalence class.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory FusionCenter Witt
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {X Y : Witt.Model ℂ} {z : ℂ} {t : RibbonStructure Y.C}

theorem IsingNumbering.globalDim (n : IsingNumbering Y t z) :
    fusionGlobalFPDim (C := Y.C) ℂ = 4 := by
  let := SimpleClass.fintype ℂ Y.C
  have u : fusionFPDim ℂ (n.e 0).rep = 1 := by
    rw [n.unit, fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ), fusionFPDim_unit]
  have f := fusionFPDim_rep_of_invertible ℂ (n.e 1) n.fermion.invertible
  rw [fusionGlobalFPDim_numbering ℂ n.e,Fin.sum_univ_three,u,f,n.spin_sq]
  norm_num

namespace IsingFactor
variable (x : IsingFactor X z)

/-- The standard ordering of the three objects. -/
def objects : Fin 3 → X.C := ![𝟙_ X.C,x.f,x.s]

theorem objects_simple (i : Fin 3) : Simple (x.objects i) := by
  fin_cases i
  · exact FusionCategory.simpleUnit ℂ
  · exact x.fermion.simple
  · exact x.simple

theorem objects_twist (i : Fin 3) :
    x.r.θ.hom.app (x.objects i) = (![1,-1,z] i : ℂ) • 𝟙 (x.objects i) := by
  fin_cases i
  · change x.r.θ.hom.app (𝟙_ X.C) = (1 : ℂ) • 𝟙 (𝟙_ X.C)
    rw [one_smul]
    exact twist_tensorUnit _
  · exact fermion_twist x.positive x.fermion
  · exact x.spin

def label (i : Fin 3) : SimpleClass X.C :=
  @SimpleClass.of _ _ _ (x.objects i) (x.objects_simple i)

def labelIso (i : Fin 3) : (x.label i).rep ≅ x.objects i :=
  @SimpleClass.repOfIso _ _ _ (x.objects i) (x.objects_simple i)

theorem label_twist (i : Fin 3) :
    twistScalar ℂ x.r (x.label i) = (![1,-1,z] i : ℂ) := by
  apply smul_left_injective ℂ (id_nonzero (x.label i).rep)
  exact (twistScalar_smul_id ℂ x.r (x.label i)).trans (twist_iso (x.labelIso i) (x.objects_twist i))

include x in
theorem nonpointed : ¬ IsPointedTensorCategory (C := X.C) := by
  intro pt
  let := (pt x.s x.simple).isEquivalence_tensorLeft
  exact x.fermion.ne_unit ⟨(Functor.FullyFaithful.ofFullyFaithful (tensorLeft x.s)).preimageIso
    (X := x.f) (Y := 𝟙_ X.C) (x.fixed.some ≪≫ (ρ_ x.s).symm)⟩

/-- Primitive spin twist separates all three simple classes. -/
def labels (hz : IsPrimitiveRoot z 16) : Fin 3 ≃ SimpleClass X.C := by
  letI := SimpleClass.fintype ℂ X.C
  refine Equiv.ofBijective x.label ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · intro i j h
    apply ising_twist_injective hz
    rw [← x.label_twist, ← x.label_twist,h]
  · rw [Fintype.card_fin, FusionGrading.rank_of_four_nonpointed x.dim x.nonpointed]

/-- The simple object is determined by its twist in this Ising category. -/
theorem iso_of_twist (hz : IsPrimitiveRoot z 16) (i : Fin 3) (V : X.C) [Simple V]
    (h : x.r.θ.hom.app V = (![1,-1,z] i : ℂ) • 𝟙 V) : Nonempty (V ≅ x.objects i) := by
  obtain ⟨j,hj⟩ := (x.labels hz).surjective (SimpleClass.of V)
  change x.label j = _ at hj
  have e : (x.label j).rep ≅ V := eqToIso (congrArg SimpleClass.rep hj) ≪≫ SimpleClass.repOfIso V
  have ij : j = i := by
    apply ising_twist_injective hz
    rw [← x.label_twist]
    apply smul_left_injective ℂ (id_nonzero (x.label j).rep)
    exact (twistScalar_smul_id ℂ x.r (x.label j)).trans (twist_iso e h)
  subst i
  exact ⟨e.symm ≪≫ x.labelIso j⟩

/-- Computing the Gauss sum in the three labels gives the central charge. -/
theorem charge (hz : IsPrimitiveRoot z 16) [Fintype (SimpleClass X.C)] :
    multiplicativeCentralCharge x.r = z := by
  let a := x.labels hz
  have u : fusionFPDim ℂ (a 0).rep = 1 :=
    (fusionFPDim_iso ℂ (x.labelIso 0)).trans (fusionFPDim_unit ℂ)
  have f : fusionFPDim ℂ (a 1).rep = 1 := fusionFPDim_rep_of_invertible ℂ (a 1)
    (x.fermion.invertible.of_iso (x.labelIso 1).symm)
  have d := x.dim
  rw [fusionGlobalFPDim_numbering ℂ a] at d
  have spin : fusionFPDim ℂ (a 2).rep ^ 2 = 2 := by
    rw [Fin.sum_univ_three,u,f] at d
    linarith
  have twists (i : Fin 3) : twistScalar ℂ x.r (a i) = (![1,-1,z] i : ℂ) := x.label_twist i
  rw [multiplicativeCentralCharge_eq x.r (x.r.isModular_iff_isMugerNondegenerate.mpr X.nd)]
  have hr := x.positive
  unfold PositiveRibbon at hr
  simp only [hr, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Complex.ofReal_pow]
  rw [← Equiv.sum_comp a, ← Equiv.sum_comp a (fun j => fusionFPDim ℂ j.rep ^ 2),d]
  rw [Fin.sum_univ_three, u, f, spin, twists, twists, twists]
  norm_num

include x in
theorem fermionic (hz : IsPrimitiveRoot z 16) : FermionicFour X z := by
  let := SimpleClass.fintype ℂ X.C
  exact FermionicFour.of_ribbon ⟨x.f,x.fermion⟩ x.dim x.positive (x.charge hz)

include x in
/-- Fixing the primitive spin twist determines the braided equivalence class. -/
theorem equivalent (hz : IsPrimitiveRoot z 16) (y : IsingFactor Y z) :
    Nonempty (ModelEquivalence Y X) := by
  have n := hz.ne_one (by decide)
  exact anisotropic_unique ((y.fermionic hz).class_eq (x.fermionic hz))
    ((y.fermionic hz).anisotropic n) ((x.fermionic hz).anisotropic n)

include x in
theorem opposite_equivalent (hz : IsPrimitiveRoot z 16)
    (n : IsingNumbering Y t z⁻¹) (ht : PositiveRibbon t) :
    Nonempty (ModelEquivalence Y.reverse X) := by
  let y := n.factor ht n.globalDim
  apply x.equivalent hz
  have w := y.reverse (inv_ne_zero (hz.ne_zero (by decide)))
  rw [inv_inv] at w
  exact w

/-- Dualization preserves the twist. Consequently reversing the braiding
and transporting the dual sends each label to the matching Ising sector. -/
theorem dual_partner (hz : IsPrimitiveRoot z 16) (n : IsingNumbering Y t z⁻¹)
    (ht : PositiveRibbon t) (E : ModelEquivalence Y.reverse X) (i : Fin 3) :
    Nonempty (E.equiv.functor.obj (fusionDualClass ℂ (n.e i)).rep ≅ x.objects i) := by
  let V := (fusionDualClass ℂ (n.e i)).rep
  let F := E.equiv.functor
  let := simple_obj F V
  apply x.iso_of_twist hz i
  have tw : t.θ.hom.app V = (![1,-1,z⁻¹] i : ℂ) • 𝟙 V := by
    unfold V
    rw [← twistScalar_smul_id ℂ, ribbonTwist_dual_over, n.twist]
  have nz : (![1,-1,z⁻¹] i : ℂ) ≠ 0 := by
    fin_cases i <;> simp [hz.ne_zero (by decide)]
  have inv : (![1,-1,z⁻¹] i : ℂ)⁻¹ = ![1,-1,z] i := by fin_cases i <;> simp
  have v := reverse_twist (X := Y) tw nz
  rw [inv] at v
  erw [← (reverse_positive (X := Y) ht).map_app x.positive F E.equiv.fullyFaithfulFunctor,
    v,F.map_smul,F.map_id]
  rfl

end IsingFactor
end CatLib.ModularHeight
