/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:11:16 +08:00
-/
module

public import CatLib.Modular.WZW.HighestTranslation

/-! # Diagonal multiplicities are monotone in the source label

Apply the Cartan summand projection to a diagonal intertwiner.
Its highest coefficient on the left is unchanged. The resulting
coefficient vectors can therefore be used to prove independence.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory MonoidalCategory Module QuantumGroup QuantumGroup.Lusztig DynkinType
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {t : DynkinType} {k : ℕ} (a b c : Weight t k)
local notation "D" => t.quantumDatum k
local notation "A" => a.alcoveModule
local notation "B" => b.alcoveModule
local notation "C" => c.alcoveModule
local notation "H" => a.integrableModule ⟶ a.integrableModule ⊗ c.integrableModule
local notation "H'" => b.integrableModule ⟶ b.integrableModule ⊗ c.integrableModule

/-- The top line on the left is acted on by a vector on the right. -/
def diagonalCoeff : (H) →ₗ[ℂ] (C).obj.V where
  toFun f := a.topSlice (C) (f.hom.val.hom.hom a.alcoveVector)
  map_add' _ _ := map_add (a.topSlice (C)) _ _
  map_smul' _ _ := map_smul (a.topSlice (C)) _ _

theorem diagonalCoeff_ne (f : H) (hf : f ≠ 0) : a.diagonalCoeff c f ≠ 0 := by
  let : Mono f := mono_of_nonzero_from_simple hf
  let F := TypeOne.forget (D) ⋙ FiniteModuleRep.forget ℂ (t.restricted k)
  have inj : Function.Injective f.hom.val.hom.hom :=
    (ModuleCat.mono_iff_injective (F.map f)).mp inferInstance
  exact a.topSlice_ne (Y := C) (a.alcoveVector_highest.map f.hom
    (fun e => a.alcoveVector_highest.ne_zero (inj (e.trans (map_zero _).symm))))

theorem diagonalCoeff_proj (f : H) :
    (C).p.proj 0 (a.diagonalCoeff c f) = a.diagonalCoeff c f := by
  change (C).p.proj 0 (a.topSlice (C) _) = a.topSlice (C) _
  rw [topSlice,LinearMap.smul_apply,map_smul]
  congr 1
  apply leftCoeff_zero_degree
  rw [a.topIndex_degree]
  exact (proj_map f a.degree a.alcoveVector).trans
    (congrArg f.hom.val.hom.hom a.alcoveVector_highest.proj)

theorem diagonalCoeff_killed (f : H) (i : Fin t.rank) (hi : a.val i = 0) :
    (C).obj.ρ (dp (D) .pos i 1) (a.diagonalCoeff c f) = 0 := by
  have h (x : (A).obj.V) :
      (A).p.basis.repr ((A).obj.ρ (dp (D) .pos i 1) x) a.topIndex = 0 := by
    have e := (A).p.proj_repr a.degree ((A).obj.ρ (dp (D) .pos i 1) x) a.topIndex
    have hd : displacement (D) .pos i 1 = t.cartan i := by
      ext j
      simp [displacement]
      rfl
    rw [ite_eq_left a.topIndex_degree, WeightModule.proj_dp, hd, a.proj_below_top_zero i hi,
      map_zero,map_zero,Finsupp.zero_apply] at e
    exact e.symm
  have e : ((A).tensor (C)).obj.ρ (dp (D) .pos i 1) (f.hom.val.hom.hom a.alcoveVector) = 0 :=
    (f.hom.val.comm (dp (D) .pos i 1) a.alcoveVector).symm.trans
      ((congrArg f.hom.val.hom.hom (a.alcoveVector_highest.killed i 1 (by decide))).trans
        (map_zero _))
  change (C).obj.ρ _ (a.topSlice (C) _) = 0
  rw [topSlice,LinearMap.smul_apply,map_smul,← leftCoeff_raise (A) (C) a.topIndex i h,
    e,map_zero,smul_zero]

theorem diagonal_translate (hle : b.val ≤ a.val) (f : H') :
    ∃ g : H, a.diagonalCoeff c g = b.diagonalCoeff c f := by
  obtain ⟨d,he⟩ := a.exists_add_left b hle
  obtain ⟨r⟩ := d.retract_sum b a he
  obtain ⟨s,_,hi,hs⟩ := sum_top he r
  let g : H := (typeOne (D)).homMk
    (r.i.hom ≫ (d.alcoveModule ◁ f.hom) ≫ prependTop r (C))
  refine ⟨g,?_⟩
  change a.topSlice (C) ((prependTop r (C)).val.hom.hom
    (TensorProduct.map (LinearMap.id (R := ℂ) (M := d.alcoveModule.obj.V))
      f.hom.val.hom.hom (r.i.hom.val.hom.hom a.alcoveVector))) = _
  erw [hi,map_smul,TensorProduct.map_tmul]
  rw [map_smul,map_smul]
  exact topSlice_prependTop he r hs (C) _

end CatLib.WZW.Weight
