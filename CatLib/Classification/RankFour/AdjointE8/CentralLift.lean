/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:36:16 +08:00
-/
module

public import CatLib.Models.RankFour.AdjointE8
public import CatLib.Models.SlTwo.RibbonWeights
public import CatLib.Models.SlTwo.ADE.Matrix
public import CatLib.FusionCategory.Center.LocalMonodromy
public import CatLib.FusionCategory.Witt.CenterPositivity

/-! # The central Fibonacci lift in the E₈ module model

The restriction column at vertex 6 is supported on weights 6, 12, 16 and
22. They all have twist exp(4πi / 5). Consequently this simple is local
and its central crossing on the even part has self-monodromy exp(−4πi / 5).
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open SlTwo SlTwo.SU2 SlTwo.SU2.E8
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] comm moduleFusion moduleRigid modulePreadditive Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1200000

local notation "R" => RibbonCategory.ribbon (C := SU2 28)
local notation "M" => SimpleClass.rep (numbering 6)

/-- Restriction along the E₈ free module functor, in the original numbering. -/
theorem restriction (i : Weight 28) (j : Fin 8) :
    (Module.finrank ℂ (line 28 i ⟶ (numbering j).rep.A) : ℤ) = e8Induction i j := by
  let e := adjointHomLinearEquiv ℂ (RightModules.freeAdjunction algebra.X)
    (line 28 i) (numbering j).rep
  exact (congrArg (fun n : ℕ => (n : ℤ)) e.finrank_eq).trans (induced i j)

theorem common_twist (i : Weight 28) (p : e8Induction i 6 ≠ 0) :
    SlTwo.twist 28 i = SlTwo.twist 28 6 :=
  (SlTwo.Height.twist_eq_iff 28 i 6).mpr
    ((show ∀ a : Weight 28, e8Induction a 6 ≠ 0 →
      (a + 1 : ℕ) * (a + 1) ≡ 7 * 7 [MOD 4 * (28 + 2)] by decide +kernel) i p)

theorem twist_six :
    (R).θ.hom.app (M).A = SlTwo.twist 28 6 • 𝟙 (M).A := by
  apply Semisimple.map_ext_simple (𝟭 (SU2 28)) (IsMultifusionCategory.semisimple ℂ (M).A)
  intro t f
  obtain ⟨i,rfl⟩ := (SU2.labels 28).surjective t
  let e : (SU2.labels 28 i).rep ≅ line 28 i := SimpleClass.repOfIso (line 28 i)
  by_cases nf : f = 0
  · simp [nf]
  have a : e.inv ≫ f ≠ 0 := fun o => nf (by simpa using congrArg (fun g => e.hom ≫ g) o)
  have p : 0 < Module.finrank ℂ (line 28 i ⟶ (M).A) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,a⟩
  have w : e8Induction i 6 ≠ 0 := by rw [← restriction]; exact_mod_cast p.ne'
  have q := (R).θ.hom.naturality (e.inv ≫ f)
  change (e.inv ≫ f) ≫ (R).θ.hom.app (M).A = (R).θ.hom.app (line 28 i) ≫ e.inv ≫ f at q
  erw [SU2.twist_line,common_twist i w,Linear.smul_comp,Category.id_comp] at q
  apply (cancel_epi e.inv).mp
  change e.inv ≫ f ≫ _ = e.inv ≫ f ≫ _
  simpa only [Category.assoc,Linear.comp_smul,Category.comp_id] using q

/-- The monodromy of the central lift has exact order five. -/
def phase : ℂ := (SlTwo.twist 28 6)⁻¹

theorem primitive_phase : IsPrimitiveRoot phase 5 := by
  have e : SlTwo.twist 28 6 = Complex.exp (2 * ↑Real.pi * Complex.I * ((2 : ℂ) / 5)) := by
    rw [SlTwo.twist_def]
    congr 1
    norm_num
    ring
  unfold phase
  rw [e]
  exact (Complex.isPrimitiveRoot_exp_of_coprime 2 5 (by decide) (by decide)).inv

theorem central_six : HasCentralMonodromy M phase :=
  LocalModules.centralMonodromy_of_scalar etale (R).toBraidingTwist
    ((SU2.standard_positive 28).twist_eq_id etale) M twist_six

/-- The intrinsic central scalar survives passage to the even part. -/
theorem central_phase : HasCentralMonodromy (labels 1).rep phase := by
  have q : (even.simpleEquiv (labels 1)).val = numbering 6 :=
    even.restrictedLabels_val numbering vertex even_indices 1
  let := even.simple_underlying (labels 1).rep
  let e : (labels 1).rep.obj ≅ M :=
    (SimpleClass.repOfIso (labels 1).rep.obj).symm ≪≫ eqToIso (congrArg SimpleClass.rep q)
  exact central_six.of_map even.property.ι e

end CatLib.RankFour.AdjointE8
