/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:26:24 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.BlockNonvanishing
import all CatLib.FusionCategory.Dimension.BlockGram

/-! # The sum of paired traces on a multifusion tensor unit -/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [MultifusionCategory k C]

omit [IsAlgClosed k] in
/-- A simple object belongs to a column for some simple summand of the unit. -/
theorem exists_column_of_simple (X : C) [Simple X] :
    ∃ (V : C) (_ : Simple V) (v : Retract V (𝟙_ C)), column v X := by
  classical
  obtain ⟨n, V, hs, ⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) (𝟙_ C)
  let F := tensorLeft X
  obtain ⟨i, hi⟩ : ∃ i, ¬ IsZero (F.obj (V i)) := by
    by_contra! zero
    apply (Simple.not_isZero X)
    apply IsZero.of_iso _ ((ρ_ X).symm ≪≫ F.mapIso e ≪≫ F.mapBiproduct V)
    apply (IsZero.iff_id_eq_zero _).mpr
    exact biproduct.hom_ext _ _ fun i => (zero i).eq_of_tgt _ _
  let v : Retract (V i) (𝟙_ C) := ⟨biproduct.ι V i ≫ e.inv, e.hom ≫ biproduct.π V i, by simp⟩
  refine ⟨_, hs i, v, ?_⟩
  let : Simple (X ⊗ 𝟙_ C) := Simple.of_iso (ρ_ X)
  let : Mono (X ◁ v.i) := inferInstanceAs (Mono ((v.map F).i))
  exact isIso_of_mono_of_nonzero (fun h => hi (IsZero.of_mono_eq_zero _ h))

/-- A map of the unit is invertible if all its simple components are nonzero. -/
theorem unit_isIso_of_components (z : End (𝟙_ C))
    (nz : ∀ {U : C} [Simple U] (u : Retract U (𝟙_ C)), unitComponent k u z ≠ 0) :
    IsIso z.asHom := by
  let : Epi z.asHom := by
    apply Abelian.epi_of_cokernel_π_eq_zero
    by_contra nonzero
    have nzero : ¬ IsZero (cokernel z.asHom) := fun h => nonzero (h.eq_zero_of_tgt _)
    obtain ⟨i, p, epi⟩ := (LocallyFinite.finite_length (k := k) _).exists_epi_simple nzero
    let q := cokernel.π z.asHom ≫ p
    let : Epi q := inferInstanceAs (Epi (cokernel.π z.asHom ≫ p))
    let : Projective i.rep := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) _
    let u : Retract i.rep (𝟙_ C) := ⟨Projective.factorThru (𝟙 _) q, q, Projective.factorThru_comp _ _⟩
    apply nz u
    unfold unitComponent
    have eq : u.i ≫ z.asHom ≫ u.r = 0 := by
      change _ ≫ z.asHom ≫ cokernel.π z.asHom ≫ p = _
      simp
    simp only [eq, show (End.of (0 : i.rep ⟶ i.rep)) = 0 from rfl, map_zero]
  exact isIso_of_epi_end k _

/-- The paired traces on a simple and on its dual are contracted along the middle strand. -/
def pairedUnitTrace {X : C} (s : X ≅ (doubleDual C).obj X) : End (𝟙_ C) :=
  leftQuantumTrace ((s.hom ⊗ₘ rightAdjointMate s.inv) ≫ (doubleDualTensor _ _).hom)

variable {U : C} [Simple U] (u : Retract U (𝟙_ C))

/-- At its left endpoint a simple contributes its positive squared norm. -/
theorem pairedUnitTrace_component {V : C} [Simple V] (v : Retract V (𝟙_ C))
    (i : SimpleClass C) (s : i.rep ≅ (doubleDual C).obj i.rep) (hi : block u v i.rep) :
    unitComponentLinear k u (pairedUnitTrace k s).asHom = blockNorm k u v i := by
  have prod := leftQuantumTrace_tensor_of_right_action k s.hom (rightAdjointMate s.inv) _
    (rightUnitAction_of_column k v hi.2 _)
  rw [show (pairedUnitTrace k s).asHom = _ from prod, map_smul, smul_eq_mul, mul_comm]
  rw [component_apply]
  exact ((blockNormOfIso_independent (X := i.rep) k u v _ s).trans (norm_product k u v s)).symm

/-- The contribution at a different left endpoint vanishes. -/
theorem pairedUnitTrace_component_eq_zero (i : SimpleClass C)
    (s : i.rep ≅ (doubleDual C).obj i.rep) (h : ¬ IsIso (u.i ▷ i.rep)) :
    unitComponentLinear k u (pairedUnitTrace k s).asHom = 0 := by
  let X := i.rep
  let : Simple (𝟙_ C ⊗ X) := Simple.of_iso (λ_ X)
  let : Mono (u.i ▷ X) := inferInstanceAs (Mono (u.map (tensorRight X)).i)
  have uz : u.i ▷ X = 0 := by
    by_contra ne
    exact h (isIso_of_mono_of_nonzero ne)
  let z := u.r ≫ u.i
  have zero : leftUnitAction z X = 0 := by simp [z, leftUnitAction, comp_whiskerRight, uz]
  let cup := η_ X (Xᘁ : C)
  have hc := leftUnitAction_naturality z cup
  rw [leftUnitAction_tensor, zero, MonoidalPreadditive.zero_whiskerRight, comp_zero, leftUnitAction_unit] at hc
  have hcup : u.i ≫ cup = 0 := by
    calc
      _ = u.i ≫ z ≫ cup := by simp [z, ← Category.assoc, u.retract]
      _ = 0 := by rw [← hc, comp_zero]
  obtain ⟨V, hV, v, hv⟩ := exists_column_of_simple k X
  have prod := leftQuantumTrace_tensor_of_right_action k s.hom (rightAdjointMate s.inv) _
    (rightUnitAction_of_column k v hv _)
  rw [show (pairedUnitTrace k s).asHom = _ from prod, map_smul, component_apply]
  have tr : u.i ≫ (leftQuantumTrace s.hom).asHom ≫ u.r = 0 := by
    change u.i ≫ (cup ≫ _ ≫ _) ≫ u.r = _
    simp only [Category.assoc, ← Category.assoc u.i cup, hcup, zero_comp]
  unfold unitComponent
  simp only [tr, show (End.of (0 : U ⟶ U)) = 0 from rfl, map_zero, smul_zero]

variable [CharZero k] [Fintype (SimpleClass C)]

/-- In each row the sum of the paired traces is totally positive. -/
theorem pairedUnitTrace_row_totallyPositive (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    IsTotallyPositiveAlgebraic (∑ i, unitComponentLinear k u (pairedUnitTrace k (s i)).asHom) := by
  classical
  let a (i : SimpleClass C) := unitComponentLinear k u (pairedUnitTrace k (s i)).asHom
  let I := {i : SimpleClass C // IsIso (u.i ▷ i.rep)}
  have pos (i : I) : IsTotallyPositiveAlgebraic (a i.1) := by
    obtain ⟨V, hV, v, col⟩ := exists_column_of_simple k i.1.rep
    have hb : block u v i.1.rep := ⟨i.2, col⟩
    rw [show a i.1 = _ from pairedUnitTrace_component k u v i.1 (s _) hb]
    exact (blockNorm_totallyPositive k u v hb).1
  let b (i : I) : algebraicClosure ℚ k := ⟨a i, (pos i).choose⟩
  let total := ∑ i : I, b i
  have val : (total : k) = ∑ i, a i := by
    simp only [total, IntermediateField.coe_sum, b]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun i : SimpleClass C => IsIso (u.i ▷ i.rep))) (by simp)]
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro i _ hi
    exact pairedUnitTrace_component_eq_zero k u i (s i) (by simpa using hi)
  have mem : ∑ i, a i ∈ algebraicClosure ℚ k := val ▸ total.property
  refine ⟨mem, fun σ => ?_⟩
  choose r hr er using fun i : I => (pos i).choose_spec σ
  let j := SimpleClass.of U
  have hj : block u u j.rep := block_of_retract u u (Retract.ofIso (SimpleClass.repOfIso U))
    ⟨unit_row k u, (columnUnit k u).property⟩
  refine ⟨∑ i : I, r i, Finset.sum_pos (fun i _ => hr i) ⟨⟨j, hj.1⟩, Finset.mem_univ _⟩, ?_⟩
  rw [show (⟨_, mem⟩ : algebraicClosure ℚ k) = total from Subtype.ext val.symm]
  simp only [total, map_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => er i

/-- The sum is an automorphism even when the tensor unit decomposes. -/
theorem pairedUnitTrace_sum_isIso (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    IsIso (∑ i, (pairedUnitTrace k (s i)).asHom) := by
  apply unit_isIso_of_components k (End.of _)
  intro U hU u
  obtain ⟨mem, pos⟩ := pairedUnitTrace_row_totallyPositive k u s
  let σ : algebraicClosure ℚ k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨r, hr, er⟩ := pos σ
  intro hz
  rw [← component_apply] at hz
  change unitComponentLinear k u (∑ i, (pairedUnitTrace k (s i)).asHom) = 0 at hz
  rw [map_sum] at hz
  have h : (⟨_, mem⟩ : algebraicClosure ℚ k) = 0 := Subtype.ext hz
  rw [h, map_zero] at er
  exact Complex.ofReal_ne_zero.mpr hr.ne' er.symm

end CatLib.BlockMorita
