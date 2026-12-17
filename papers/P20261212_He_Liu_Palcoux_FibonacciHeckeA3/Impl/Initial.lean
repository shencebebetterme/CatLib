/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.ExceptionalAlgebras
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.RegularSix
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.TraceSix
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.TwoBase
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Complement
public import CatLib.FusionCategory.Morita.RegularRestriction

/-! # A rank-two action from the algebra on the largest exceptional simple

The argument uses the rank-eight dual twice. Restrict its action
on the six right modules to the six-object fusion subcategory.
This is the regular action. The double dual then acts by right
translations, hence on the two remaining simple classes of the dual.
This replaces the appeal to the external rank-two module over A₂.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open HeckeRules ModuleInternalHom Actions DualModuleCategory
open scoped goldenRatio Classical MonoidalLeftAction
attribute [local instance] mixedFusion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {C : Type} [Category.{0} C] [FusionCategory ℂ C]
    (h : HeckeCenter C) (e : Fin 7 ≃ SimpleClass C) (dims : Row.r2.Realizes e)

section ViaEight
variable (M : SemisimpleModuleModel.{0} ℂ C)
local notation "D" => DualModuleCategory C M.carrier ℂ

include dims in
theorem via_eight (m : SimpleClass M.carrier) {A : C}
    (q : ModuleInternalHom C m.rep m.rep A)
    (two : Module.finrank ℂ (A ⟶ A) = 2) (dim : fusionFPDim ℂ A = 9 + 12*φ)
    (six : Nat.card (SimpleClass M.carrier) = 6)
    (eight : (h.along (mixedComparison M) (exactAction M)).m = candidate 2 0) :
    GoldenRatio.HasRankTwoModule C := by
  let := finite_model M
  let := M.nonzero
  let := fusion ℂ M.semisimple M.indecomposable
  let := (fusion ℂ M.semisimple M.indecomposable).rigid
  let := DualModuleCategory.linearModuleCategory ℂ (exactAction M)
  let := SimpleClass.fintype ℂ D
  obtain ⟨g,u,d,t⟩ := (h.along (mixedComparison M) (exactAction M)).eight_unreverse eight
  obtain ⟨S,mem⟩ := Eight.six_subcategory g u t
  let r := fusionWitness (C := D) ℂ m.rep m.rep
  have a := paired_ends M.semisimple M.indecomposable m q r
  let := S.fusionCategory
  let := RestrictAction.action S.property.ι M.carrier
  obtain ⟨T⟩ := Eight.regular_six g u d S mem M.semisimple six m r
    (a.2.trans two) (a.1.trans dim)
  obtain ⟨F,⟨mon⟩,add,lin⟩ := of_regular_restriction ℂ S.property.ι T
  exact eight_complement e dims g S mem F

end ViaEight

variable (A : Mon C) (obj : ∀ i, Module.finrank ℂ ((e i).rep ⟶ A.X) = RankSixX6.support i)
include dims obj in
private theorem carrier :
    Module.finrank ℂ (A.X ⟶ A.X) = 2 ∧ fusionFPDim ℂ A.X = 9 + 12*φ := by
  let := SimpleClass.fintype ℂ C
  constructor
  · have t := hom_finrank_map_eq_sum_simples ℂ (𝟭 C) A.X A.X
    change Module.finrank ℂ (A.X ⟶ A.X) = ∑ i : SimpleClass C,
      Module.finrank ℂ (i.rep ⟶ A.X) * Module.finrank ℂ (A.X ⟶ i.rep) at t
    simp_rw [← simple_hom_finrank_swap ℂ _ A.X] at t
    rw [t, ← e.sum_comp]
    simp only [obj]
    decide
  · rw [fusionFPDim_sum_simples, ← e.sum_comp]
    have d (i : Fin 7) : fusionFPDim ℂ (e i).rep = Row.r2.dim i := dims i
    simp only [obj, d, RankSixX6.support, Nat.cast_add, add_mul, Finset.sum_add_distrib,
      apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num [Row.dim, Row.a, Row.b]
    ring

include dims obj in
theorem rank_two_of_largest (hm : h.m = candidate 2 1) (unit : (e 0).rep ≅ 𝟙_ C)
    (fusion6 : ∀ i j, fusionMultiplicity ℂ (e i).rep (e 6).rep (e j).rep = RankSixX6.rightX6 i j)
    (largest : h.X 9 ≅ (e 6).rep) (sep : IsSeparableAlgebraObject A.X) :
    GoldenRatio.HasRankTwoModule C := by
  let := RightModules.finiteAbelian ℂ A
  let ss := RightModules.semisimple_of_fusion ℂ sep
  have conn : Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1 :=
    (Linear.homCongr ℂ unit.symm (Iso.refl A.X)).finrank_eq.trans (obj 0)
  let irr := RightModules.indecomposable_of_separable_of_finrank_one ℂ A.X sep conn
  let R := RightModules.regular A.X
  let : Simple R := RightModules.simple_regular_of_finrank_one ℂ A.X (ss _) conn
  let m := SimpleClass.of R
  let M : SemisimpleModuleModel.{0} ℂ C := ⟨RightModules A.X,ss,⟨m⟩,irr⟩
  let q := fusionWitness (C := C) ℂ m.rep m.rep
  have diag (i : Fin 7) : Module.finrank ℂ (m.rep ⟶ (e i).rep ⊙ₗ m.rep) =
      Module.finrank ℂ ((e i).rep ⟶ A.X) := by
    rw [(ss _).finrank_simple_swap ℂ m]
    exact (Linear.homCongr ℂ ((actionLeft _ (e i).rep).mapIso (SimpleClass.repOfIso R))
      (SimpleClass.repOfIso R)).finrank_eq.trans
      (LinearAdjunction.homEquiv ℂ (rightModuleMonad A.X).adj (e i).rep R).finrank_eq.symm
  obtain ⟨a⟩ := internal_end_iso e ss m q A.X diag
  obtain ⟨two,dim⟩ := carrier e dims A obj
  have six := RankSixX6.rank_of_algebra e unit fusion6 dims A sep obj
  let := mixedFusion M
  have eight := h.along_six hm e unit fusion6 dims largest A sep obj (mixedComparison M) (exactAction M)
  exact h.via_eight e dims M m q ((Linear.homCongr ℂ a a).finrank_eq.trans two)
    ((fusionFPDim_iso ℂ a).trans dim) six eight

/-- The algebra built from the coordinates in §5 supplies a rank-two
module category over the exceptional category itself. -/
theorem exceptional_two (hm : h.m = candidate 2 1)
    (cells : ∀ i : SimpleClass C, fusionFPDim ℂ i.rep = 8 + 12*φ →
      Nonempty (AlgebraX6.Cells i.rep)) : GoldenRatio.HasRankTwoModule C := by
  obtain ⟨g,R,_,_,_,f,⟨i⟩⟩ := h.exceptional_rules hm
  have dim : fusionFPDim ℂ (g 6).rep = 8 + 12*φ := by
    erw [R.dim (6 : Fin 7)]
    change ((8 : ℕ) : ℝ) + (12 : ℕ) * φ = _
    norm_num
  obtain ⟨B,b,_,s,_⟩ := AlgebraX6.rank_six g R.unitIso (cells _ dim).some f R.dim
  exact h.rank_two_of_largest g R.dim B b hm R.unitIso f i s

end CatLib.MoritaClassification.HeckeCenter
