/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:07:03 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.BraidingExt
public import CatLib.FusionCategory.FSymbol.Multiplicity
public import CatLib.CategoryTheory.Monoidal.Centralizer.Closure
public import CatLib.TensorCategory.Braided.Twist

/-! # Balancing and transparency in a multiplicity-free realization

Double braiding acts by the product of the two R-symbols. This detects
the Müger center on generators and gives the balancing relation on each
individual fusion channel.
-/

@[expose] public section
noncomputable section
namespace FSymbol.Realization
open CategoryTheory MonoidalCategory CatLib
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k S : Type*} [Field k] [Fintype S] {N : S → S → S → Prop}
    {C : Type*} [Category* C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] (P : Realization k C N)

theorem v_doubleBraiding (s t u : S) :
    P.v s t u ≫ (doubleBraiding (P.X s) (P.X t)).hom =
      (P.rSymbol s t u * P.rSymbol t s u) • P.v s t u := by
  rw [doubleBraiding,Iso.trans_hom,← Category.assoc,P.v_braiding,
    Linear.smul_comp,P.v_braiding,smul_smul]

theorem centralizes_iff (s t : S) :
    Centralizes (P.X s) (P.X t) ↔
      ∀ u, N s t u → P.rSymbol s t u * P.rSymbol t s u = 1 := by
  constructor
  · intro h u n
    apply smul_left_injective k (P.v_ne_zero n)
    dsimp only
    rw [← P.v_doubleBraiding,h,Category.comp_id,one_smul]
  · intro h
    exact (P.braiding_comp_braiding_eq_smul h).trans (one_smul _ _)

variable [MonoidalPreadditive C]

theorem centralizes_all_iff (h : P.Generates) (X : C) :
    braidedCentralizer (⊤ : ObjectProperty C) X ↔ ∀ s, Centralizes X (P.X s) := by
  refine ⟨fun c s => c _ trivial, fun c Y _ => ?_⟩
  unfold Centralizes
  apply h.map_ext (tensorLeft X)
  intro s i
  rw [show (tensorLeft X).map i = X ◁ i from rfl, ← doubleBraiding_naturality_right,
    c, Category.id_comp]
  exact (Category.comp_id (X ◁ i)).symm

theorem transparent_iff (h : P.Generates) (s : S) :
    braidedCentralizer (⊤ : ObjectProperty C) (P.X s) ↔
      ∀ t u, N s t u → P.rSymbol s t u * P.rSymbol t s u = 1 := by
  simp only [P.centralizes_all_iff h, P.centralizes_iff]

/-- Balancing on a single nonzero channel for any scalar twist table. -/
theorem balancing [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (r : TensorCategory.IsTwist θ)
    (d : S → k) (e : ∀ s, θ.hom.app (P.X s) = d s • 𝟙 (P.X s)) {s t u : S}
    (n : N s t u) : d u = (P.rSymbol s t u * P.rSymbol t s u) * (d s * d t) := by
  have w := θ.hom.naturality (P.v s t u)
  change P.v s t u ≫ θ.hom.app _ = θ.hom.app (P.X u) ≫ P.v s t u at w
  rw [r,e,e,e,← Category.assoc,P.v_doubleBraiding] at w
  apply smul_left_injective k (P.v_ne_zero n)
  simpa only [Functor.id_obj, Functor.id_map, tensorHom_def,MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul,id_whiskerRight,whiskerLeft_id,Linear.smul_comp,
    Linear.comp_smul,Category.comp_id,Category.id_comp,smul_smul,mul_assoc,mul_comm,mul_left_comm] using w.symm

end FSymbol.Realization
