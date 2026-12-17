/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten.Algebra
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.MinimumAlgebra

/-! # The rank-ten module category from the Hecke path data

The hypotheses about the category are the regular Hecke generator
rules, a numbering of its simples, and the specified vertex and
recoupling data. Associativity, unit, connectedness, separability and
the actual action matrices are all conclusions.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.RankTen
open CategoryTheory MonoidalCategory Limits Actions
open scoped goldenRatio Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000

universe u v
variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C]
    (e : Fin 24 ≃ SimpleClass C) (unit : e 0 = fusionUnitClass ℂ)
    (fusion : ∀ i c j, categoryTable ℂ e i (generator c) j = rank24.N c i j)

include unit fusion in
/-- The regular table supplies the self-dualities needed for reconstruction. -/
def selfDual (c : Color) : ((e (generator c)).rep)ᘁ ≅ (e (generator c)).rep := by
  let := SimpleClass.fintype ℂ C
  have sq : ∀ a, rank24.N a (generator a) 0 = 1 := by decide +kernel
  have h := fusionMultiplicity_unit ℂ (e (generator c)) (e (generator c))
  rw [← unit] at h
  have d : e (generator c) = fusionDualClass ℂ (e (generator c)) := by
    by_contra ne
    rw [ite_eq_right ne] at h
    change (categoryTable ℂ e (generator c) (generator c) 0 : ℤ) = 0 at h
    rw [fusion, sq] at h
    norm_num at h
  let := simple_rightDual ℂ (e (generator c)).rep
  exact (SimpleClass.repOfIso ((e (generator c)).repᘁ)).symm ≪≫
    eqToIso (congrArg SimpleClass.rep d.symm)

include unit in
theorem multiplicities :
    GoldenRatio.HasMultiplicities e Model.r10.profile
      (carrier (e 18).rep (e 21).rep) := by
  intro i
  let u : (e 0).rep ≅ 𝟙_ C :=
    eqToIso (congrArg SimpleClass.rep unit) ≪≫ fusionUnitClassRepIso ℂ
  have h : Module.finrank ℂ ((e i).rep ⟶ 𝟙_ C) = if i = 0 then 1 else 0 := by
    rw [← (Linear.homCongr ℂ (Iso.refl (e i).rep) u).finrank_eq, simpleClass_hom_finrank]
    simp
  rw [carrier, (homBiproductLinearEquiv ℂ (e i).rep _).finrank_eq,
    Module.finrank_pi_fintype, Fin.sum_univ_three]
  change Module.finrank ℂ ((e i).rep ⟶ 𝟙_ C) + Module.finrank ℂ ((e i).rep ⟶ (e 18).rep) +
    Module.finrank ℂ ((e i).rep ⟶ (e 21).rep) = _
  rw [← Model.support_eq_profile, Regular.support, h, simpleClass_hom_finrank, simpleClass_hom_finrank]
  simp

include unit fusion in
theorem dimensions :
    1 < fusionFPDim ℂ (e 18).rep ∧ 1 < fusionFPDim ℂ (e 21).rep := by
  rw [hecke_dimensions ℂ e unit fusion, hecke_dimensions ℂ e unit fusion]
  exact ⟨one_lt_pow₀ Real.one_lt_goldenRatio (by decide),
    one_lt_pow₀ Real.one_lt_goldenRatio (by decide)⟩

variable {vtx : Vertices (e 18).rep (e 21).rep} (D : vtx.Cells)

include unit fusion in
/-- The explicit algebra on the carrier in §9, with the positive solution
for the path coefficients. -/
theorem theorem9_1_algebra :
    IsSeparableAlgebraObject D.algebra.X ∧
    Module.finrank ℂ (𝟙_ C ⟶ D.algebra.X) = 1 ∧
    GoldenRatio.HasMultiplicities e Model.r10.profile D.algebra.X := by
  obtain ⟨dp, dq⟩ := dimensions e unit fusion
  obtain ⟨conn, sep⟩ := D.connected_separable dp dq
  exact ⟨sep, conn, multiplicities e unit⟩

include unit fusion in
/-- The connected separable algebra gives the rank-ten action on actual
right modules, including all three generator matrices. -/
theorem theorem9_1_action :
    ∃ f : Fin 10 ≃ SimpleClass (RightModules D.algebra.X), ∀ c i j,
      moduleActionMatrix ℂ (e (generator c)).rep (f i) (f j) =
        (rank10.N c i j : ℤ) := by
  let u : (e 0).rep ≅ 𝟙_ C :=
    eqToIso (congrArg SimpleClass.rep unit) ≪≫ fusionUnitClassRepIso ℂ
  obtain ⟨sep, _, obj⟩ := theorem9_1_algebra e unit fusion D
  exact Model.action_of_algebra ℂ e u (selfDual e unit fusion) fusion .r10 D.algebra sep obj

include unit fusion D in
/-- Existence of an indecomposable finite semisimple lift of the rank-ten
row of Theorem 6.1. -/
theorem theorem9_1_exists : Model.r10.HasLift e :=
  (Model.r10.hasLift_iff e unit (selfDual e unit fusion) fusion).mpr
    ⟨D.algebra, theorem9_1_algebra e unit fusion D⟩

end CatLib.MoritaClassification.RankTen
