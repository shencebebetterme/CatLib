/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:12:58 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.BlockNorm
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Separating the simple quantum traces of a multifusion category

There are finitely many simple classes. Over an infinite field a linear
functional on the endomorphism space of the unit can be chosen nonzero on
the left and the opposite trace of each simple double-dual comparison.
Rescaling the comparisons then balances the two scalar traces.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
namespace CatLib.BlockMorita
open FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [MultifusionCategory k C]

omit [IsAlgClosed k] in
/-- In a semisimple category, nonzero arrows in opposite directions compose
nontrivially when the space in one of the two directions has dimension one. -/
theorem nonzero_comp_of_one_dimensional_hom {U Z : C} (i : U ⟶ Z) (p : Z ⟶ U)
    (hi : i ≠ 0) (hp : p ≠ 0) (dim : Module.finrank k (U ⟶ Z) = 1) : i ≫ p ≠ 0 := by
  let A := Abelian.image p
  let := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) A
  let := injective_of_projective A
  let π := Abelian.factorThruImage p
  let ι := Abelian.image.ι p
  let q := Injective.factorThru (𝟙 A) ι ≫ Projective.factorThru (𝟙 A) π
  have pq : p ≫ q ≫ p = p := by
    calc
      p ≫ q ≫ p = (π ≫ ι) ≫ q ≫ (π ≫ ι) := by rw [show π ≫ ι = p from Abelian.image.fac p]
      _ = π ≫ ι := by
        simp only [q, Category.assoc, Injective.comp_factorThru_assoc, Projective.factorThru_comp_assoc]
        dsimp only [A, π, ι]
        simp
      _ = p := Abelian.image.fac p
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' i hi).mp dim q
  intro h
  apply hp
  rw [← pq, ← hc, Linear.smul_comp, h, smul_zero, comp_zero]

/-- The unit-valued left trace of a simple isomorphism is nonzero even when
the unit object has several simple summands. -/
theorem simple_leftTrace_ne_zero {X : C} [Simple X] (s : X ≅ (doubleDual C).obj X) :
    (leftQuantumTrace s.hom).asHom ≠ 0 := by
  let a := η_ X (Xᘁ)
  let b := s.hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ)
  have ha : a ≠ 0 := (exactPairing_maps_ne_zero X (Xᘁ) (id_nonzero X)).1
  let := simple_rightDual k X
  have hb : b ≠ 0 := fun z =>
    (exactPairing_maps_ne_zero (Xᘁ : C) ((Xᘁ : C)ᘁ) (id_nonzero _)).2
      ((cancel_epi (s.hom ▷ (Xᘁ : C))).mp (by rw [comp_zero]; exact z))
  let E := (Linear.homCongr k (λ_ X).symm (Iso.refl X)) ≪≫ₗ tensorRightHomLinearEquiv k _ X (Xᘁ) X
  exact nonzero_comp_of_one_dimensional_hom k a b ha hb
    (E.finrank_eq.symm.trans (finrank_endomorphism_simple_eq_one k X))

/-- A functional separating a finite set of nonzero vectors from zero. -/
theorem exists_common_functional {K V I : Type*} [Field K] [Infinite K] [AddCommGroup V]
    [Module K V] [Finite I] (v : I → V) (h : ∀ i, v i ≠ 0) :
    ∃ f : Module.Dual K V, ∀ i, f (v i) ≠ 0 := by
  classical
  let H (i : I) := LinearMap.ker (Module.Dual.eval K V (v i))
  by_contra! hh
  have cover : ⋃ i, (H i : Set (Module.Dual K V)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := hh x
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨i, eq⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ cover
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K (h i)
  exact hf (show f ∈ H i from eq ▸ Submodule.mem_top)

/-- The left quantum trace of a twisted map, read through the functional `l`. -/
def measuredTrace (l : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k) (X : C) :
    (X ⟶ (doubleDual C).obj X) →ₗ[k] k where
  toFun f := l (leftQuantumTrace f).asHom
  map_add' f g := by simp [leftQuantumTrace, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' r f := by simp [leftQuantumTrace, Linear.smul_comp, Linear.comp_smul]

/-- Simultaneously balanced simple comparisons. The functional is an
auxiliary choice and no tensor compatibility is assumed of the comparisons. -/
theorem exists_balanced_functional [Infinite k] :
    ∃ (l : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k) (p : 𝟭 C ≅ doubleDual C),
      ∀ i : SimpleClass C, measuredTrace k l _ (p.hom.app i.rep) ≠ 0 ∧
        measuredTrace k l _ (p.hom.app i.rep) = measuredTrace k l (i.repᘁ : C) ((p.inv.app i.rep)ᘁ) := by
  classical
  let := SimpleClass.fintype k C
  let s (i : SimpleClass C) : i.rep ≅ (doubleDual C).obj i.rep :=
    (semisimple_iso_doubleDual k (IsMultifusionCategory.semisimple (k := k)) i.rep).some
  let d (i : SimpleClass C) := (dualIso (s i)).symm
  let v : SimpleClass C ⊕ SimpleClass C → (𝟙_ C ⟶ 𝟙_ C) :=
    Sum.elim (fun i => (leftQuantumTrace (s i).hom).asHom) (fun i => (leftQuantumTrace (d i).hom).asHom)
  have nz (i) : v i ≠ 0 := by
    obtain i|i := i
    · exact simple_leftTrace_ne_zero k (s i)
    · let := simple_rightDual k i.rep
      exact simple_leftTrace_ne_zero (X := (i.repᘁ : C)) k (d i)
  obtain ⟨l,h⟩ := exists_common_functional (K := k) v nz
  let a i := measuredTrace k l _ (s i).hom
  let b i := measuredTrace k l (i.repᘁ : C) (d i).hom
  have ha (i) : a i ≠ 0 := h (.inl i)
  have hb (i) : b i ≠ 0 := h (.inr i)
  choose c hc using fun i : SimpleClass C => IsAlgClosed.exists_pow_nat_eq (b i / a i) (show 0 < 2 by decide)
  have cn (i) : c i ≠ 0 := by
    intro eq
    exact div_ne_zero (hb i) (ha i) ((hc i).symm.trans (by simp [eq]))
  let t i := scaleIsoByUnit (Units.mk0 (c i) (cn i)) (s i)
  obtain ⟨p,hp⟩ := exists_natIso_extending_simples k (F := doubleDual C) t
  refine ⟨l,p,fun i => ?_⟩
  have iso : p.app i.rep = t i := Iso.ext (hp i)
  change measuredTrace k l _ (p.app i.rep).hom ≠ 0 ∧ measuredTrace k l _ (p.app i.rep).hom = measuredTrace k l (i.repᘁ : C) (rightAdjointMate (p.app i.rep).inv)
  rw [iso]
  change measuredTrace k l _ (c i • (s i).hom) ≠ 0 ∧
    measuredTrace k l _ (c i • (s i).hom) = measuredTrace k l _ (rightAdjointMate ((c i)⁻¹ • (s i).inv))
  rw [show ((c i)⁻¹ • (s i).inv)ᘁ = (c i)⁻¹ • (d i).hom by simp [d, dualIso, rightAdjointMate], map_smul, map_smul]
  change c i * a i ≠ 0 ∧ c i * a i = (c i)⁻¹ * b i
  exact ⟨mul_ne_zero (cn i) (ha i), by field_simp [cn i]; linear_combination -(div_eq_iff (ha i)).mp (hc i).symm⟩

end CatLib.BlockMorita
