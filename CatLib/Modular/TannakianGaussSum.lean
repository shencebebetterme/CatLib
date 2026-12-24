/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:08:49 +08:00
-/
module

public import CatLib.Modular.PointedAveraging
public import CatLib.TensorCategory.Deequivariantization.BraidedFusion
public import CatLib.FusionCategory.Grading.PrimeCentralRepresentation
public import CatLib.FusionCategory.Dimension.RegularHom

/-! # Higher Gauss sums of Tannakian de-equivariantizations

Ng–Schopieray–Wang, Theorem 5.6. Present the Tannakian subgroup by
the premodular embedding of the representations of its finite abelian
dual. The condensate is the image of the actual function algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules.Pointed
open CategoryTheory MonoidalCategory FusionCenter FiniteGroupRepresentations
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {A : C} [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (r : RibbonStructure C) (ht : r.θ.hom.app A = 𝟙 A)
    (pt : ∀ g : Support A, IsTensorInvertible g.val.rep)

include h ht pt in
/-- Invertible summands have dimension one, since tensoring by each of
them fixes the algebra and its categorical dimension is nonzero. -/
theorem pointed_dimension :
    pivotalDimension ℂ r.toBraidingTwist.toPivotal A = (fusionFPDim ℂ A : ℂ) := by
  let := SimpleClass.fintype ℂ C
  let p := r.toBraidingTwist.toPivotal
  rw [pivotalDimension_sum_simples,fusionFPDim_sum_simples,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : Module.finrank ℂ (i.rep ⟶ A) = 0
  · simp [e]
  let g : Support A := ⟨i,e⟩
  obtain ⟨_,ne⟩ := occurs g
  let m := (h.tensor_invertible_summand (pt g) ne).some
  have one : pivotalDimension ℂ p i.rep = 1 := by
    apply mul_right_cancel₀ (algebra_nonzero h r ht)
    rw [one_mul, ← pivotalDimension_tensor]
    exact congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (pivotalDimension_iso p m)
  rw [fusionFPDim_rep_of_invertible ℂ i (pt g),one,mul_one,mul_one,Complex.ofReal_natCast]

end
end CatLib.LocalModules.Pointed

namespace CatLib.Deequivariantization
open CategoryTheory MonoidalCategory FusionCenter FiniteGroupRepresentations LocalModules.Pointed
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {G : Type} [CommGroup G] [Fintype G]
    (F : FDRep ℂ G ⥤ C) [F.Braided] [F.Additive] [F.Linear ℂ] [F.Full] [F.Faithful]

local instance finiteOrderNeZero {H : Type} [Group H] [Fintype H] : NeZero (Nat.card H : ℂ) :=
  ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩

local notation "R" => Mon.X (algebra F)

omit [Functor.Linear ℂ F] [F.Full] [F.Faithful] in
theorem functionAlgebra_pointed (g : Support (R)) : IsTensorInvertible g.val.rep := by
  let := symmetricFusionStructure ℂ G
  let := SimpleClass.fintype ℂ (FDRep ℂ G)
  have ne : Module.finrank ℂ (g.val.rep ⟶ F.obj (functions ℂ G)) ≠ 0 := g.property
  rw [hom_finrank_image ℂ F] at ne
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero (right_ne_zero_of_mul hi))
  have inv := (pointed_of_commutative (K := ℂ) (G := G) i.rep inferInstance).map F
  let := FusionCategory.simpleUnit (C := C) ℂ
  let := inv.simple
  let := isIso_of_hom_simple hf
  exact inv.of_iso (asIso f).symm

omit [Functor.Linear ℂ F] [F.Full] [F.Faithful] in
theorem functionAlgebra_fpDim : fusionFPDim ℂ (R) = (Nat.card G : ℝ) := by
  let := symmetricFusionStructure ℂ G
  let f : Module.Basis G ℂ (functions ℂ G) := Pi.basisFun ℂ G
  change fusionFPDim ℂ (F.obj (functions ℂ G)) = _
  rw [fusionFPDim_map ℂ F (fun V W => (Functor.Monoidal.μIso F V W).symm)
    (Functor.Monoidal.εIso F).symm,fusionFPDim_eq_finrank,Module.finrank_eq_nat_card_basis f]

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass (LocalModules (algebra F).X))]
    (r : RibbonStructure C) (ht : ∀ V, r.θ.hom.app (F.obj V) = 𝟙 _)

/-- Both assertions of Theorem 5.6, with phase equality extended by
zero at vanishing Gauss sums. -/
theorem higherGaussSum_tannakian (n : ℤ) (cop : n.natAbs.Coprime (ribbonTwistLevel r)) :
    let h := functionAlgebra_connectedEtale F
    letI := LocalModules.braidedFusion ℂ (R) h
    letI := (LocalModules.braidedFusion ℂ (R) h).rigid
    let s := LocalModules.ribbon ℂ (R) h r (ht (functions ℂ G))
    integerGaussSum r n = (Nat.card G : ℂ) * integerGaussSum s n ∧
    higherCentralCharge s n = higherCentralCharge r n := by
  let h := functionAlgebra_connectedEtale F
  let := LocalModules.braidedFusion ℂ (R) h
  let := (LocalModules.braidedFusion ℂ (R) h).rigid
  have fix : r.θ.hom.app (R) = 𝟙 _ := ht (functions ℂ G)
  have e := integerGaussSum_pointed h r fix (functionAlgebra_pointed F) n cop
  rw [pointed_dimension h r fix (functionAlgebra_pointed F),functionAlgebra_fpDim,
    Complex.ofReal_natCast] at e
  refine ⟨e,?_⟩
  have nz : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [higherCentralCharge,higherCentralCharge,e,norm_mul,Complex.ofReal_mul,
    Complex.norm_natCast,Complex.ofReal_natCast,mul_div_mul_left _ _ nz]

end CatLib.Deequivariantization
