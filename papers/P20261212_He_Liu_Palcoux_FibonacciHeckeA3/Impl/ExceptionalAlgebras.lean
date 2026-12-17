/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.ComplementaryRetracts
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.AlgebraX6
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Braiding
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.RankSix
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.RankSixX6

/-! # From connection coordinates to the two exceptional algebras

The input to `5 and 8 is a realization of the connection's root coordinates
on the indicated Hom spaces. The charts give the values of elementary
compositions, independently of any multiplication. In §5 the four transported
products are specified separately. In §8 we use the four polarized columns
of the connection, which include both orders of the mixed term.

We construct normalized unital multiplications in the ambient fusion category,
prove associativity, connectedness and separability, and deduce rank six for
their categories of right modules. For §8 we also prove uniqueness up to
algebra isomorphism on any isomorphic carrier.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory Limits TwoSummandAlgebra
open scoped goldenRatio

attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {U : C}

private theorem dim_of_trivalents [Simple U]
    (h : 2 ≤ Module.finrank ℂ (U ⊗ U ⟶ U)) : 1 < fusionFPDim ℂ U := by
  let := SimpleClass.fintype ℂ C
  let i := SimpleClass.of U
  let s : i.rep ≅ U := SimpleClass.repOfIso U
  have pos : 0 < fusionFPDim ℂ U := (fusionFPDim_iso ℂ s) ▸ fusionFPDim_rep_pos ℂ i
  have bound : (Module.finrank ℂ (i.rep ⟶ U ⊗ U) : ℝ) * fusionFPDim ℂ i.rep ≤
      fusionFPDim ℂ (U ⊗ U) := by
    rw [fusionFPDim_sum_simples ℂ (U ⊗ U)]
    exact Finset.single_le_sum
      (f := fun j : SimpleClass C => (Module.finrank ℂ (j.rep ⟶ U ⊗ U) : ℝ) * fusionFPDim ℂ j.rep)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (fusionFPDim_rep_pos ℂ j).le)
      (Finset.mem_univ i)
  rw [(Linear.homCongr ℂ s (Iso.refl (U ⊗ U))).finrank_eq, simple_hom_finrank_swap,
    fusionFPDim_iso ℂ s, fusionFPDim_tensor] at bound
  have g : (2 : ℝ) ≤ Module.finrank ℂ (U ⊗ U ⟶ U) := by exact_mod_cast h
  exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
    (g.trans ((mul_le_mul_iff_left₀ pos).mp bound))

namespace AlgebraX5
/-- The polarized defect in the trivalent channel. -/
def defect (t w : U ⊗ U ⟶ U) : (U ⊗ U) ⊗ U ⟶ U :=
  t ▷ U ≫ w - (α_ U U U).hom ≫ U ◁ t ≫ w

/-- The two root rows, the normalized cap, the unit-output transport,
and the columns of the transport in Proposition 8.1. -/
structure Cells (U : C) where
  scalar : ℂ ≃ₗ[ℂ] (U ⊗ U ⟶ 𝟙_ C)
  tri : Module.Basis (Fin 2) ℂ (U ⊗ U ⟶ U)
  unit : ((U ⊗ U) ⊗ U ⟶ 𝟙_ C) ≃ₗ[ℂ] (Fin 2 → ℂ)
  out : ((U ⊗ U) ⊗ U ⟶ U) ≃ₗ[ℂ] (Fin 25 → ℂ)
  left : ∀ i j, unit (tri i ▷ U ≫ scalar 1) j = if i = j then 1 else 0
  right : ∀ i j, unit ((α_ U U U).hom ≫ U ◁ tri i ≫ scalar 1) j = if i = j then 1 else 0
  cap : ∀ j, out (-K (scalar 1)) j = matrix j 0
  first : ∀ j, out (defect (tri 0) (tri 0)) j = matrix j 1
  mixed : ∀ j, out (defect (tri 0) (tri 1) + defect (tri 1) (tri 0)) j = matrix j 2
  last : ∀ j, out (defect (tri 1) (tri 1)) j = matrix j 3

namespace Cells
variable (D : Cells U)

def t (u v : ℂ) := u • D.tri 0 + v • D.tri 1

theorem expand (w : U ⊗ U ⟶ U) : ∃ u v, w = D.t u v := by
  refine ⟨D.tri.repr w 0, D.tri.repr w 1, ?_⟩
  simpa only [t, Fin.sum_univ_two] using (D.tri.sum_repr w).symm

/-- The unit-output equation is automatic for all three parameters. -/
theorem unit_equation (l u v : ℂ) :
    D.t u v ▷ U ≫ D.scalar l = (α_ U U U).hom ≫ U ◁ D.t u v ≫ D.scalar l := by
  have s : D.scalar l = l • D.scalar 1 := by rw [← map_smul]; simp
  have h (i : Fin 2) :
      D.tri i ▷ U ≫ D.scalar 1 = (α_ U U U).hom ≫ U ◁ D.tri i ≫ D.scalar 1 :=
    D.unit.injective (funext fun j => (D.left i j).trans (D.right i j).symm)
  simp only [t, s, MonoidalPreadditive.add_whiskerRight,
    MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Preadditive.add_comp, Preadditive.comp_add,
    Linear.smul_comp, Linear.comp_smul, h]

private theorem polar (u v : ℂ) :
    Q (D.t u v) =
      u ^ 2 • defect (D.tri 0) (D.tri 0) +
      (u * v) • (defect (D.tri 0) (D.tri 1) + defect (D.tri 1) (D.tri 0)) +
      v ^ 2 • defect (D.tri 1) (D.tri 1) := by
  simp only [Q, t, defect, MonoidalPreadditive.add_whiskerRight,
    MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Preadditive.add_comp, Preadditive.comp_add,
    Linear.smul_comp, Linear.comp_smul, smul_add, smul_sub, smul_smul, pow_two, mul_comm v u]
  abel

/-- The categorical nonunit equation is equivalent to the exact complex
matrix equation. -/
theorem equation_iff (l u v : ℂ) : Q (D.t u v) = K (D.scalar l) ↔ Solution l u v := by
  have s : K (D.scalar l) = l • K (D.scalar 1) := by
    have h : D.scalar l = l • D.scalar 1 := by rw [← map_smul]; simp
    simp only [K, h, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, smul_sub]
  have h : l • (-K (D.scalar 1)) + Q (D.t u v) = 0 ↔ Q (D.t u v) = K (D.scalar l) := by
    rw [s, smul_neg, neg_add_eq_zero, eq_comm]
  rw [← h, D.polar, ← D.out.injective.eq_iff, map_zero D.out]
  have eq : D.out (l • (-K (D.scalar 1)) +
        (u ^ 2 • defect (D.tri 0) (D.tri 0) +
        (u * v) • (defect (D.tri 0) (D.tri 1) + defect (D.tri 1) (D.tri 0)) +
        v ^ 2 • defect (D.tri 1) (D.tri 1))) =
      matrix.mulVec ![l, u ^ 2, u * v, v ^ 2] := by
    funext j
    have hm := D.mixed j
    rw [map_add, Pi.add_apply] at hm
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, D.cap,
      D.first, hm, D.last]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  rw [eq, Solution]

variable [Simple U]

include D in
theorem dim : 1 < fusionFPDim ℂ U := by
  apply dim_of_trivalents
  rw [Module.finrank_eq_card_basis D.tri, Fintype.card_fin]

variable (d : 1 < fusionFPDim ℂ U)
include D d in
/-- A normalized witness realizing the nonzero exact solution. -/
theorem normalized_algebra :
    ∃ B : Mon C, ∃ S : Splitting B U,
      S.cap = D.scalar lambda₀ ∧ S.trivalent = D.t u₀ 1 ∧ Simple (RightModules.regular B.X) :=
  regular_of_two_equations d (D.scalar lambda₀)
    ((map_ne_zero_iff _ D.scalar.injective).mpr lambda₀_ne_zero) (D.t u₀ 1)
    (D.unit_equation _ _ _) ((D.equation_iff _ _ _).mpr normalized.1)

include D d in
/-- Every separable multiplication has coordinates on the same orbit. -/
theorem orbit {B : Mon C} (S : Splitting B U) (sep : IsSeparableAlgebraObject B.X) :
    ∃ r : ℂ, r ≠ 0 ∧ S.cap = r ^ 2 • D.scalar lambda₀ ∧ S.trivalent = r • D.t u₀ 1 := by
  obtain ⟨l, hl⟩ := D.scalar.surjective S.cap
  obtain ⟨u,v,hv⟩ := D.expand S.trivalent
  have eq := propositionA2_equation S
  rw [← hl, hv, D.equation_iff, solution_iff] at eq
  have vn : v ≠ 0 := by
    intro z
    apply S.cap_ne_zero_of_separable ℂ d sep
    rw [← hl, eq.1, z]
    simp
  exact ⟨v, vn, by rw [← hl, eq.1, ← map_smul]; rfl,
    by rw [hv, eq.2]; simp [t, smul_add, smul_smul]⟩

include D in
/-- Proposition 8.1, with the connection's Hom-space coordinates as input.
Uniqueness is up to isomorphism of monoid objects. -/
theorem proposition8_1 :
    ∃ B : Mon C, Nonempty (B.X ≅ (𝟙_ C) ⊞ U) ∧
      Module.finrank ℂ (𝟙_ C ⟶ B.X) = 1 ∧ IsSeparableAlgebraObject B.X ∧
      ∀ A : Mon C, (A.X ≅ (𝟙_ C) ⊞ U) → IsSeparableAlgebraObject A.X → Nonempty (A ≅ B) := by
  have d := D.dim
  obtain ⟨B, T, hp, ht, reg⟩ := D.normalized_algebra d
  refine ⟨B, ⟨T.iso⟩, Frobenius.connected_of_simple_regular ℂ _,
    Frobenius.separable_of_simple_regular ℂ _, ?_⟩
  intro A i sep
  obtain ⟨S⟩ := Splitting.exists_of_iso ℂ d i
  obtain ⟨r,nz,p,t'⟩ := D.orbit d S sep
  exact S.iso_of_scale T nz (by rw [hp]; exact p) (by rw [ht]; exact t')

end Cells
end AlgebraX5

namespace AlgebraX6

def b (j : Fin 19) : ℂ := (root j).b.val / den
def a (j : Fin 19) : ℂ := (root j).a.val / den

/-- The cap, vertex chart, and elementary compositions computed by
connection transport. The ordering of the two trivalent inputs in a
right-associated product is outer then inner. -/
structure Cells (U : C) where
  p : U ⊗ U ⟶ 𝟙_ C
  tri : (Fin 19 → ℂ) ≃ₗ[ℂ] (U ⊗ U ⟶ U)
  unit : ((U ⊗ U) ⊗ U ⟶ 𝟙_ C) ≃ₗ[ℂ] (Fin 19 → ℂ)
  out : ((U ⊗ U) ⊗ U ⟶ U) ≃ₗ[ℂ] (Fin 525 → ℂ)
  rootUnit : ∀ t, unit (tri t ▷ U ≫ p) = t
  bUnit : ∀ j, unit ((α_ U U U).hom ≫ U ◁ tri b ≫ p) j = (unitRemote j).b.val / den
  aUnit : ∀ j, unit ((α_ U U U).hom ≫ U ◁ tri a ≫ p) j = (unitRemote j).a.val / den
  rootCap : ∀ j, out (p ▷ U ≫ (λ_ U).hom) j = if j.val = 0 then 1 else 0
  remoteCap : ∀ j, out ((α_ U U U).hom ≫ U ◁ p ≫ (ρ_ U).hom) j = transportedCap j
  block : ∀ t s j, out (tri t ▷ U ≫ tri s) j =
    if 0 < j.val ∧ j.val < 362 then t (first j) * s (second j) else 0
  bB : ∀ j, out ((α_ U U U).hom ≫ U ◁ tri b ≫ tri b) j = (remote j).bB.val / (den : ℂ)^2
  aH : ∀ j, out ((α_ U U U).hom ≫ U ◁ tri a ≫ tri a) j = (remote j).aH.val / (den : ℂ)^2
  aB : ∀ j, out ((α_ U U U).hom ≫ U ◁ tri b ≫ tri a) j = (remote j).aB.val / (den : ℂ)^2
  bH : ∀ j, out ((α_ U U U).hom ≫ U ◁ tri a ≫ tri b) j = (remote j).bH.val / (den : ℂ)^2

namespace Cells
variable (D : Cells U)

theorem cap_nz : capScalar.val • D.p ≠ 0 := by
  apply smul_ne_zero cap_ne_zero
  intro z
  have h := D.rootCap 0
  simp [z] at h

theorem expand : D.tri f = D.tri b + (Real.sqrt 3 : ℂ) • D.tri a := by
  rw [← map_smul, ← map_add]
  congr 1
  funext j
  simp only [f, Pair.val, b, a, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The nineteen scalar equations, as an identity of morphisms. -/
theorem unit_equation : D.tri f ▷ U ≫ (capScalar.val • D.p) =
    (α_ U U U).hom ≫ U ◁ D.tri f ≫ (capScalar.val • D.p) := by
  rw [Linear.comp_smul, Linear.comp_smul, Linear.comp_smul]
  congr 1
  apply D.unit.injective
  rw [D.rootUnit, D.expand]
  funext j
  simp only [MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
    Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
    map_smul, map_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, D.aUnit, D.bUnit,
    unit_output, Pair.val]
  ring

/-- Contraction by the transported trivalent. -/
theorem product (j : Fin 525) :
    D.out ((α_ U U U).hom ≫ U ◁ D.tri f ≫ D.tri f) j = transportedProduct j := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [D.expand]
  simp only [MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
    Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
    map_smul, map_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, D.bB, D.aH, D.aB, D.bH,
    transportedProduct]
  linear_combination (remote j).aH.val / (den : ℂ)^2 * hs

/-- All 525 nonunit coordinates, as a single identity of morphisms. -/
theorem equation : Q (D.tri f) = K (capScalar.val • D.p) := by
  apply D.out.injective
  funext j
  simp only [Q, K, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, D.product, D.block, D.rootCap, D.remoteCap, cap_value]
  exact sub_eq_sub_iff_add_eq_add.mpr ((trivalent_output j).trans (add_comm _ _))

include D in
theorem dim [Simple U] : 1 < fusionFPDim ℂ U := by
  apply dim_of_trivalents
  rw [← D.tri.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  decide

include D in
/-- The categorical algebra witness of §5, with the trivalent of Table 2
and the normalized scalar `3φ` on the cap. -/
theorem section5_algebra [Simple U] :
    ∃ B : Mon C, ∃ S : Splitting B U, S.cap = capScalar.val • D.p ∧ S.trivalent = D.tri f ∧
      Module.finrank ℂ (𝟙_ C ⟶ B.X) = 1 ∧ IsSeparableAlgebraObject B.X := by
  obtain ⟨B,S,hp,ht,reg⟩ :=
    regular_of_two_equations D.dim _ D.cap_nz _ D.unit_equation D.equation
  exact ⟨B, S, hp, ht, Frobenius.connected_of_simple_regular ℂ _,
    Frobenius.separable_of_simple_regular ℂ _⟩

end Cells
end AlgebraX6

section Applications
variable (e : Fin 7 ≃ SimpleClass C) (unit : (e 0).rep ≅ 𝟙_ C)

include unit in
private theorem support (j : Fin 7) {B : C} (g : B ≅ (𝟙_ C) ⊞ (e j).rep) (i : Fin 7) :
    Module.finrank ℂ ((e i).rep ⟶ B) = (if i = 0 then 1 else 0) + (if i = j then 1 else 0) := by
  have add := (homToBiconeEquiv ℂ (BinaryBiproduct.bicone (𝟙_ C) (e j).rep)
    biprod.total (e i).rep).finrank_eq.trans (Module.finrank_prod ..)
  rw [(Linear.homCongr ℂ (Iso.refl (e i).rep) g).finrank_eq, add,
    ← (Linear.homCongr ℂ (Iso.refl (e i).rep) unit).finrank_eq,
    simpleClass_hom_finrank, simpleClass_hom_finrank]
  simp

include unit in
/-- The category of modules from the §8 coordinates realizes the rank-six
action on the principal exceptional shading. -/
theorem AlgebraX5.rank_six (D : AlgebraX5.Cells (e 5).rep)
    (fusion : ∀ i j, fusionMultiplicity ℂ (e i).rep (e 5).rep (e j).rep = RankSix.rightX5 i j) :
    ∃ B : Mon C, (∀ i, Module.finrank ℂ ((e i).rep ⟶ B.X) = RankSix.support i) ∧
      Module.finrank ℂ (𝟙_ C ⟶ B.X) = 1 ∧ IsSeparableAlgebraObject B.X ∧
      Nat.card (SimpleClass (RightModules B.X)) = 6 := by
  obtain ⟨B, ⟨g⟩, conn, sep, _⟩ := D.proposition8_1
  exact ⟨B, support e unit 5 g, conn, sep,
    RankSix.rank_of_algebra ℂ e unit fusion B sep (support e unit 5 g)⟩

include unit in
/-- The category of modules from the §5 coordinates realizes a rank-six
action on the exceptional category. -/
theorem AlgebraX6.rank_six (D : AlgebraX6.Cells (e 6).rep)
    (fusion : ∀ i j, fusionMultiplicity ℂ (e i).rep (e 6).rep (e j).rep = RankSixX6.rightX6 i j)
    (dims : Row.r2.Realizes e) :
    ∃ B : Mon C, (∀ i, Module.finrank ℂ ((e i).rep ⟶ B.X) = RankSixX6.support i) ∧
      Module.finrank ℂ (𝟙_ C ⟶ B.X) = 1 ∧ IsSeparableAlgebraObject B.X ∧
      Nat.card (SimpleClass (RightModules B.X)) = 6 := by
  obtain ⟨B, S, _, _, conn, sep⟩ := D.section5_algebra
  exact ⟨B, support e unit 6 S.iso, conn, sep,
    RankSixX6.rank_of_algebra e unit fusion dims B sep (support e unit 6 S.iso)⟩
end Applications

end CatLib.MoritaClassification
