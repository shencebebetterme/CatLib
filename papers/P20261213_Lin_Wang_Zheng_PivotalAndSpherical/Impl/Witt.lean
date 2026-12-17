/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261213_Lin_Wang_Zheng_PivotalAndSpherical.Impl.Obstruction
public import CatLib.FusionCategory.Witt.ChargeObstruction

/-! # The Witt calculation in §2

Lin, Wang and Zheng, [*Pivotal and spherical structures on fusion categories*](https://hexagonmath.org/pdf/2612.01691v2),
Theorem 2.1. The inputs here are relations between actual classes of
nondegenerate braided categories, together with the indicated ribbon data.
The existence of a center and the obstruction to every pivot on its base
follow from those inputs.
-/

@[expose] public section
noncomputable section
namespace CatLib.LinWangZheng
open CategoryTheory MonoidalCategory FusionCenter Witt
open scoped ComplexConjugate
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- The paper's convention for a braided center equivalence `Z(C) ≃ D`. -/
abbrev CenterEquivalence (C : Type*) [Category* C] [FusionCategory ℂ C] (D : Model ℂ) :=
  letI := reverseBraiding (Center C)
  LinearBraidedEquivalence ℂ (Center C) D.C

/-- The three conclusions of Theorem 2.1 for a specified braided model `D`.
Uniqueness ranges over all pivots. -/
structure CenterObstruction (D : Model ℂ) : Prop where
  center : ∃ (C : Type 1) (_ : Category.{0} C) (_ : FusionCategory ℂ C),
    Nonempty (CenterEquivalence C D)
  unique : Subsingleton (PivotalStructure D.C)
  charge : ∃ j : PivotalStructure D.C, j.IsSpherical ∧ pivotalCentralCharge j = -1
  no_pivot : ∀ {C : Type 1} [Category.{0} C] [FusionCategory ℂ C],
    CenterEquivalence C D → ¬ AdmitsPivotalStructure C

/-- The obstruction also applies to base categories in arbitrary universes. -/
theorem CenterObstruction.no_pivot_of_equivalence {D : Model ℂ} (h : CenterObstruction D)
    {C : Type*} [Category* C] [FusionCategory ℂ C] (E : CenterEquivalence C D) :
    ¬ AdmitsPivotalStructure C := by
  refine corollary_1_2 ?_ E
  obtain ⟨p, _, hp⟩ := h.charge
  intro q
  rw [h.unique.elim q p, hp]
  norm_num

/-- Witt triviality supplies an actual center. A unique pivotal structure
of charge `-1` then rules out pivots on every possible base. -/
theorem centerObstruction_of_witt_zero {D : Model ℂ} (zero : classOf D = 0)
    (charge : SphericalChargeWithTrivialInvertibles D (-1)) : CenterObstruction D :=
  ⟨exists_reverse_center zero, charge.unique, charge.spherical,
    fun {_} _ _ => corollary_1_2 (charge.charge_ne_one (by norm_num))⟩

/-- The Deligne product `D = (E^γ)⊠³ ⊠ Eʳᵉᵛ` of Theorem 2.1. -/
def exampleModel (E : Model ℂ) (σ : ℂ ≃+* ℂ) : Model ℂ :=
  let G := E.conjugate σ
  ((G.tensor G).tensor G).tensor E.reverse

variable {E I₂₁ I₇ : Model ℂ} {σ : ℂ ≃+* ℂ} {ζ : ℂ}

/-- Cubing the conjugated Witt class gives the original class, so `[D]=0`. -/
theorem exampleModel_zero (e : classOf E = classOf I₂₁)
    (a : classOf I₂₁ = 3 • classOf I₇) (b : classOf (I₂₁.conjugate σ) = classOf I₇) :
    classOf (exampleModel E σ) = 0 := by
  have g : classOf (E.conjugate σ) = classOf I₇ := by
    rw [← conjugate_classOf, e, conjugate_classOf, b]
  unfold exampleModel
  simp only [tensor_class, reverse_class, g, e, a]
  abel

/-- For a primitive sixteenth root, `(ζ¹⁵)³ * ζ⁻⁵ = ζ⁴⁰ = -1`. -/
theorem charge_phase (hz : IsPrimitiveRoot ζ 16) (hs : σ ζ = ζ ^ 3) :
    σ (ζ ^ 5) * σ (ζ ^ 5) * σ (ζ ^ 5) * conj (ζ ^ 5) = -1 := by
  have h8 : ζ ^ 8 = -1 := by
    have eq : (ζ ^ 8) ^ 2 = 1 := by rw [← pow_mul]; exact hz.pow_eq_one
    exact (sq_eq_one_iff.mp eq).resolve_left (hz.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have norm : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by decide)
  have nz : ζ ≠ 0 := by intro e; simp [e] at norm
  rw [map_pow, hs, map_pow, ← Complex.inv_eq_conj norm, inv_pow,
    ← pow_mul, ← pow_add, ← pow_add, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ nz)]
  calc
    _ = (ζ ^ 16) ^ 2 * ζ ^ 8 * ζ ^ 5 := by ring
    _ = _ := by rw [hz.pow_eq_one, h8, one_pow, one_mul]

/-- Theorem 2.1 from its conformal Witt relations and the dimension and
spin charge of the Ising comparison category. The dimension signature,
Galois change of charge, and product calculation are consequences. -/
theorem theorem_2_1_of_witt_data [Fintype (SimpleClass I₂₁.C)]
    (hz : IsPrimitiveRoot ζ 16) (hs : σ ζ = ζ ^ 3)
    (e : classOf E = classOf I₂₁) (a : classOf I₂₁ = 3 • classOf I₇)
    (b : classOf (I₂₁.conjugate σ) = classOf I₇)
    (inv : ∀ X : E.C, IsTensorInvertible X → Nonempty (X ≅ 𝟙_ E.C))
    {r : RibbonStructure E.C} {t : RibbonStructure I₂₁.C}
    (hr : PositiveRibbon r) (ht : PositiveRibbon t)
    (dim : categoricalDimOfIso ℂ (fun i : SimpleClass I₂₁.C => drinfeldIso i.rep) = (2 : ℂ)^2)
    (phase : multiplicativeCentralCharge t = ζ ^ 5) :
    CenterObstruction (exampleModel E σ) := by
  have h := SphericalChargeWithTrivialInvertibles.of_positive e inv hr ht
  rw [phase] at h
  have sign := dimRoot_conjugate_of_class_eq σ e
    (dimRoot_conjugate_of_nat_sq σ I₂₁ _ 2 (by simpa using dim))
  have g := h.conjugate σ sign
  have charge := ((g.tensor g).tensor g).tensor h.reverse
  rw [charge_phase hz hs] at charge
  exact centerObstruction_of_witt_zero (exampleModel_zero e a b) charge

/-- Apply the calculation directly to the local modules over a connected
étale algebra. Both the Witt class and positivity descend from `S`. -/
theorem theorem_2_1_of_condensation {S : Model ℂ} [Fintype (SimpleClass I₂₁.C)]
    (A : S.C) [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (hz : IsPrimitiveRoot ζ 16) (hs : σ ζ = ζ ^ 3)
    (e : classOf S = classOf I₂₁) (a : classOf I₂₁ = 3 • classOf I₇)
    (b : classOf (I₂₁.conjugate σ) = classOf I₇)
    (inv : letI := LocalModules.braidedFusion ℂ A ha
           ∀ X : LocalModules A, IsTensorInvertible X → Nonempty (X ≅ 𝟙_ (LocalModules A)))
    {r : RibbonStructure S.C} {t : RibbonStructure I₂₁.C}
    (hr : PositiveRibbon r) (ht : PositiveRibbon t)
    (dim : categoricalDimOfIso ℂ (fun i : SimpleClass I₂₁.C => drinfeldIso i.rep) = (2 : ℂ)^2)
    (phase : multiplicativeCentralCharge t = ζ ^ 5) :
    CenterObstruction (exampleModel (S.condense A ha) σ) :=
  theorem_2_1_of_witt_data hz hs ((condensation S A ha).symm.trans e) a b inv
    (LocalModules.positiveRibbon A ha hr) ht dim phase

end CatLib.LinWangZheng
