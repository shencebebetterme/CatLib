/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.AdjunctionMultiplicities
public import CatLib.Classification.RankTwo.Center.Induction
public import CatLib.FusionCategory.Grothendieck.RankTwo

/-! # Central restriction columns in rank two

The input from ENO Proposition 5.4 is the isomorphism
`FI(V) ≅ V ⊞ ((X ⊗ V) ⊗ X)`. The three Gram entries, the unit column
and the nonvanishing of every column are proved here.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section

namespace CatLib.RankTwo

open CatLib CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical QuadraticAlgebra

variable (k : Type*) [Field k] [IsAlgClosed k]
  (C : Type*) [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A based identification of the actual Grothendieck ring with its rank-two normal form. -/
structure Presentation where
  x : SimpleClass C
  n : ℕ
  ringEquiv : K n ≃+* GrothendieckRing C
  generator : ringEquiv ω = GrothendieckRing.of x.rep
  ne_unit : x ≠ fusionUnitClass k
  labels : ∀ i : SimpleClass C, i = fusionUnitClass k ∨ i = x

/-- The normal form supplies this data from the rank alone. -/
theorem nonempty_presentation (hrank : Fintype.card (SimpleClass C) = 2) :
    Nonempty (Presentation k C) := by
  obtain ⟨x, n, f, hx, hf⟩ := grothendieck_normal_form k C hrank
  refine ⟨⟨x, n, f, hf, hx, ?_⟩⟩
  have he : (Finset.univ.erase (fusionUnitClass (C := C) k)).card = 1 := by
    simp [Finset.card_erase_of_mem, hrank]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp he
  have h (i : SimpleClass C) : i ≠ fusionUnitClass k ↔ i = a := by
    simpa using (show i ∈ Finset.univ.erase (fusionUnitClass k) ↔ i ∈ ({a} : Finset _) by rw [ha])
  exact fun i => or_iff_not_imp_left.mpr fun hi => ((h i).mp hi).trans ((h x).mp hx).symm

namespace Presentation

variable {k C} (P : Presentation k C)

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
private theorem unit_class :
    GrothendieckRing.of (fusionUnitClass (C := C) k).rep = 1 :=
  (GrothendieckRing.of_iso (fusionUnitClassRepIso k)).trans GrothendieckRing.of_unit

/-- In the quadratic algebra, an arbitrary object's coordinates are its two Hom multiplicities. -/
theorem coordinates (V : C) : P.ringEquiv.symm (GrothendieckRing.of V) =
    ⟨Module.finrank k ((fusionUnitClass k).rep ⟶ V), Module.finrank k (P.x.rep ⟶ V)⟩ := by
  have univ_pair : (Finset.univ : Finset (SimpleClass C)) = {fusionUnitClass k, P.x} := by
    ext i
    simp [P.labels i]
  rw [GrothendieckRing.of_eq_sum_simples k V, univ_pair, Finset.sum_pair P.ne_unit.symm,
    map_add, map_zsmul, map_zsmul, unit_class, map_one, ← P.generator, RingEquiv.symm_apply_apply]
  ext <;> simp [zsmul_eq_mul]

/-- Underlying object in the rank-two central induction formula. -/
def kernelObj (V : C) := V ⊞ ((P.x.rep ⊗ V) ⊗ P.x.rep)

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
theorem kernel_class (V : C) :
    P.ringEquiv.symm (GrothendieckRing.of (P.kernelObj V)) =
      P.ringEquiv.symm (GrothendieckRing.of V) + ω * P.ringEquiv.symm (GrothendieckRing.of V) * ω := by
  have h := GrothendieckRing.of_shortExact _
    (ShortComplex.Splitting.ofHasBinaryBiproduct V ((P.x.rep ⊗ V) ⊗ P.x.rep)).shortExact
  change P.ringEquiv.symm (GrothendieckRing.of (V ⊞ _)) = _
  rw [h]
  simp only [GrothendieckRing.of_tensor, map_add, map_mul, ← P.generator, RingEquiv.symm_apply_apply]

section

variable {D : Type*} [Category* D] [Abelian D] (F : D ⥤ C)

def column (b : SimpleClass D) : ℕ × ℕ :=
  (restrictionCoeff k F (fusionUnitClass k) b, restrictionCoeff k F P.x b)

theorem column_ne_zero [F.Additive] [F.Faithful] (b : SimpleClass D) : P.column F b ≠ (0, 0) := by
  intro h
  have hz (i : SimpleClass C) : Module.finrank k (i.rep ⟶ F.obj b.rep) = 0 := by
    rcases P.labels i with rfl | rfl
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have hd := hom_finrank_map_eq_sum_simples k (𝟭 C) (F.obj b.rep) (F.obj b.rep)
  simp [hz] at hd
  have hn : 𝟙 (F.obj b.rep) ≠ 0 := by
    intro hh
    exact id_nonzero b.rep (F.map_injective (by simpa using hh))
  let : Nontrivial (F.obj b.rep ⟶ F.obj b.rep) := ⟨_, _, hn⟩
  exact (Module.finrank_pos (R := k) (M := (F.obj b.rep ⟶ F.obj b.rep))).ne' hd

end

variable {D : Type*} [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
  (F : D ⥤ C)

/-- The matrix of FI in the simple basis has columns (2,n) and (n,2+n²). -/
theorem gram {I : C ⥤ D} [F.Additive] [F.Linear k] (adj : F ⊣ I)
    (hI : ∀ j : SimpleClass C, Nonempty (F.obj (I.obj j.rep) ≅ P.kernelObj j.rep)) :
    (∑ b, (P.column F b).1 ^ 2) = 2 ∧
    (∑ b, (P.column F b).1 * (P.column F b).2) = P.n ∧
    (∑ b, (P.column F b).2 ^ 2) = P.n ^ 2 + 2 := by
  have eval (j : SimpleClass C) :
      (⟨Module.finrank k ((fusionUnitClass k).rep ⟶ F.obj (I.obj j.rep)),
        Module.finrank k (P.x.rep ⟶ F.obj (I.obj j.rep))⟩ : K P.n) =
        P.ringEquiv.symm (GrothendieckRing.of j.rep) +
          ω * P.ringEquiv.symm (GrothendieckRing.of j.rep) * ω := by
    rw [← P.coordinates, GrothendieckRing.of_iso (hI j).some, P.kernel_class]
  have hu := eval (fusionUnitClass k)
  have hx := eval P.x
  rw [unit_class, map_one] at hu
  rw [← P.generator, RingEquiv.symm_apply_apply] at hx
  have h00 := congrArg QuadraticAlgebra.re hu
  have h01 := congrArg QuadraticAlgebra.re hx
  have h11 := congrArg QuadraticAlgebra.im hx
  simp [QuadraticAlgebra.omega] at h00 h01 h11
  simp only [column, pow_two, adjoint_gram k adj]
  exact ⟨by omega, by omega, by exact_mod_cast (by linarith only [h11] :
    (Module.finrank k (P.x.rep ⟶ F.obj (I.obj P.x.rep)) : ℤ) = P.n * P.n + 2)⟩

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] in
theorem unit_column [F.Monoidal] : P.column F (fusionUnitClass k) = (1, 0) := by
  have e := F.mapIso (fusionUnitClassRepIso k) ≪≫ (Functor.Monoidal.εIso F).symm ≪≫
    (fusionUnitClassRepIso (C := C) k).symm
  have val (i : SimpleClass C) : restrictionCoeff k F i (fusionUnitClass k) =
      if i = fusionUnitClass k then 1 else 0 :=
    (Linear.homCongr k (Iso.refl i.rep) e).finrank_eq.trans (simpleClass_hom_finrank k _ _)
  simp [column, val, P.ne_unit]

/-- The four central columns are forced by the categorical induction formula. -/
theorem restriction_columns {I : C ⥤ D} [F.Additive] [F.Linear k] [F.Monoidal] [F.Faithful]
    (adj : F ⊣ I) (hI : ∀ j : SimpleClass C, Nonempty (F.obj (I.obj j.rep) ≅ P.kernelObj j.rep)) :
    Finset.univ.val.map (P.column F) = {(1, 0), (1, P.n), (0, 1), (0, 1)} := by
  obtain ⟨h₁, h₂, h₃⟩ := P.gram F adj hI
  apply induction_columns
  · exact Multiset.mem_map.mpr ⟨fusionUnitClass k, Finset.mem_univ _, P.unit_column F⟩
  · intro h
    obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp h
    exact P.column_ne_zero F b hb
  · simpa only [Multiset.map_map, Function.comp_def, Finset.sum_map_val] using h₁
  · simpa only [Multiset.map_map, Function.comp_def, Finset.sum_map_val] using h₂
  · simpa only [Multiset.map_map, Function.comp_def, Finset.sum_map_val] using h₃

end Presentation
end CatLib.RankTwo
