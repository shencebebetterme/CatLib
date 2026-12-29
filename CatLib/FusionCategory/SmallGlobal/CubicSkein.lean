/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:50:27 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.CubicSpectrum

/-! # The cubic skein parameters at global dimension nine -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal.Cubic.Table
open CategoryTheory MonoidalCategory FusionCenter BraidTower TensorLink
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
variable {r : RibbonStructure C} (T : Table r)
local notation "a" => T.A
local notation "b" => T.B
local notation "q" => T.q
local notation "d" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r
local notation "w" => twistScalar ℂ r (T.B 0)
local notation "X" => SimpleClass.rep (T.B 0)
open Category MonoidalLinear Limits

def parameters (z : ℂ) : Parameters where
  dim := z^2 + (z^2)⁻¹
  twist := z
  linear := (z^2)⁻¹ - z^2
  vacuum := (z⁻¹ + z^2) * (z⁻¹ - (z^2)⁻¹)

theorem parameters_active : (parameters w).vacuum ≠ 0 := by
  have nz := twist_ne (r:=r) (b 0)
  have ne : w ≠ 1 := by
    intro h
    have e := T.ninth
    rw [h] at e
    norm_num at e
  apply mul_ne_zero
  · intro h
    have eq : w^3 = -1 := by
      field_simp at h
      linear_combination h
    have e := T.primitive.pow_eq_one
    rw [show (9:ℕ) = 3*3 by decide,pow_mul,eq] at e
    norm_num at e
  intro h
  field_simp at h
  exact ne (by linear_combination h)

def part : Retract (a 0).rep (X ⊗ X) := ((T.edge 3 0).mpr (by decide)).some

def vacuumIso : (a 0).rep ≅ 𝟙_ C :=
  eqToIso (congrArg SimpleClass.rep T.unit) ≪≫ fusionUnitClassRepIso ℂ

def vacuum : Retract (𝟙_ C) (X ⊗ X) where
  i := T.vacuumIso.inv ≫ T.part.i
  r := T.part.r ≫ T.vacuumIso.hom
  retract := by simp [T.part.retract_assoc]

private theorem proj : projector T.vacuum = T.part.r ≫ T.part.i := by
  simp [projector,vacuum]

private theorem rank_one : Module.finrank ℂ ((a 0).rep ⟶ X ⊗ X) = 1 :=
  (T.mult 3 0).trans (by decide)

private theorem through {j : L} (f : j.rep ⟶ X ⊗ X) :
    f ≫ projector T.vacuum = if j = a 0 then f else 0 := by
  rw [T.proj]
  split_ifs with e
  · subst j
    have ne : T.part.i ≠ 0 := fun h => id_nonzero _ (by rw [← T.part.retract,h,zero_comp])
    obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ ne).mp T.rank_one f
    rw [Linear.smul_comp,T.part.retract_assoc]
  have zero : f ≫ T.part.r = 0 := by
    by_contra n
    have := isIso_of_hom_simple n
    apply e
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨asIso (f ≫ T.part.r)⟩
  rw [← assoc,zero,zero_comp]

theorem eigen : w • (projector T.vacuum ≫ (β_ X X).hom) = projector T.vacuum := by
  have h := T.spectrum.1 T.part.i
  rw [Linear.comp_smul,one_smul] at h
  rw [T.proj,assoc,← Linear.comp_smul,h]

theorem quad : (β_ X X).hom ≫ (β_ X X).hom =
    𝟙 (X ⊗ X) + (parameters w).linear • (β_ X X).hom +
      (parameters w).vacuum • projector T.vacuum := by
  apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple (k:=ℂ) _)
  intro j f
  change f ≫ _ = f ≫ _
  by_cases n : f = 0
  · rw [n,zero_comp,zero_comp]
  have nz := twist_ne (r:=r) (b 0)
  suffices ∃ v : ℂ, T.OnLine j (w * v) ∧
      v^2 = 1 + (parameters w).linear * v + (if j = a 0 then (parameters w).vacuum else 0) by
    obtain ⟨v,l,hv⟩ := this
    have ev : f ≫ (β_ X X).hom = v • f := by
      have h := l f
      rw [Linear.comp_smul,mul_smul] at h
      exact smul_right_injective _ nz h
    rw [Preadditive.comp_add,Preadditive.comp_add,comp_id,Linear.comp_smul,Linear.comp_smul,
      T.through,← assoc,ev,Linear.smul_comp,ev,smul_smul,smul_smul,← pow_two,hv,add_smul,
      add_smul,one_smul]
    split <;> simp
  obtain ⟨i,rfl⟩ := T.vertex.surjective j
  have m := (T.edge 3 i).mp (occurs_of_in n)
  have eq : T.vertex 0 = a 0 := rfl
  rw [← eq,Equiv.apply_eq_iff_eq]
  change i ∈ ([0,2,4] : List (Fin 6)) at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · refine ⟨w⁻¹,by rw [mul_inv_cancel₀ nz]; exact T.spectrum.1,?_⟩
    rw [ite_eq_left rfl]
    dsimp only [parameters]
    field_simp
    ring
  · refine ⟨-w^2,?_,?_⟩
    · rw [show w * -w^2 = -w^3 by ring]
      exact T.spectrum.2.1
    rw [ite_eq_right (by decide)]
    dsimp only [parameters]
    field_simp
    ring
  refine ⟨(w^2)⁻¹,?_,?_⟩
  · rw [show w * (w^2)⁻¹ = w^8 by field_simp; exact T.primitive.pow_eq_one.symm]
    exact T.spectrum.2.2
  rw [ite_eq_right (by decide)]
  dsimp only [parameters]
  field_simp
  ring

def skein : Skein (parameters w) X where
  ribbon := r
  unit := T.vacuum
  dim := by rw [ribbonTrace_id_eq_ribbonSimpleDimension,T.db,T.q_zero]; rfl
  nonzero := by
    change w^2 + (w^2)⁻¹ ≠ 0
    rw [← T.q_zero,← T.db]
    exact ribbonSimpleDimension_ne_zero r _
  twist := by
    rw [ribbonTrace_self_braiding]
    change w * d (b 0) = w * (w^2 + (w^2)⁻¹)
    rw [T.db,T.q_zero]
  square := by simpa only [Shape.constant,one_smul,Shape.cut] using T.quad
  eigen := T.eigen
  active := T.parameters_active

theorem spans : T.skein.Spans := by
  let : ExactPairing X X := exactPairingCongrRight T.selfDual.some
  intro R h up cross proj
  refine T.full R h up cross ?_
  intro n
  have m : Module.finrank ℂ (𝟙_ C ⟶ X ⊗ X) = 1 :=
    (Linear.homCongr ℂ T.vacuumIso.symm (Iso.refl _)).finrank_eq.trans T.rank_one
  obtain ⟨c,eq⟩ := T.skein.contract_eq m (tower X n)
  rw [eq]
  exact (h _).smul c (proj n)

end CatLib.SmallGlobal.Cubic.Table
