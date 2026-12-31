/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:11:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrimitiveCommutant

/-! # A basis of the simultaneous intertwiner and primitive equations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge.Weighted
open groupCohomology Boundary Sphere Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000



variable {r : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ (Ordered r 4) V} {τ : Representation ℂ (Ordered r 4) W}
    {b : cocycles₁ (Rep.of σ)}


def witnesses (b : cocycles₁ (Rep.of σ)) : Submodule ℂ (Module.End ℂ V × V) where
  carrier := {p | Intertwines σ p.1 ∧ Sends b p.1 p.2}
  zero_mem' := by simp [Intertwines,Sends,diff]
  add_mem' := by
    rintro ⟨L,x⟩ ⟨M,y⟩ ⟨⟨a,c⟩,e,f⟩ ⟨⟨d,p⟩,j,k⟩
    dsimp only at *
    simp only [Set.mem_ofPred_eq,Intertwines,Sends,Prod.fst_add,Prod.snd_add,
      LinearMap.add_apply,map_add,a,c,d,p,e,f,j,k]
    simp [diff]
    constructor <;> abel
  smul_mem' := by
    rintro t ⟨L,x⟩ ⟨⟨a,c⟩,e,f⟩
    dsimp only at *
    simp only [Set.mem_ofPred_eq,Intertwines,Sends,Prod.smul_fst,Prod.smul_snd,
      LinearMap.smul_apply,map_smul,a,c,e,f]
    simp [diff,smul_sub]

variable [FiniteDimensional ℂ V]

def basisTest (b : cocycles₁ (Rep.of σ)) (v : V) : Prop :=
  ∀ i : Fin (finrank ℂ (witnesses b)), let L := (finBasis ℂ (witnesses b) i).val.1
    Sends b L (L v)

def residual (b : cocycles₁ (Rep.of σ)) (v : V) (g : Ordered r 4) :
    witnesses b →ₗ[ℂ] V where
  toFun p := p.val.1 (b g) - diff σ (p.val.1 v) g
  map_add' p q := by
    simp only [Submodule.coe_add,Prod.fst_add,LinearMap.add_apply,diff,map_add]; abel
  map_smul' t p := by
    simp [diff,smul_sub]

theorem basisTest_iff {v} : basisTest b v ↔ Respects b v := by
  refine ⟨fun h => ?_,fun m i => m _ (finBasis ℂ (witnesses b) i).property.1 _
    (finBasis ℂ (witnesses b) i).property.2⟩
  have k (g) (e : ∀ i, residual b v g (finBasis ℂ (witnesses b) i) = 0) :
      residual b v g = 0 := (finBasis ℂ (witnesses b)).ext e
  have z := k (Four.zero r) fun i => sub_eq_zero.mpr (h i).1
  have o := k (Four.one r) fun i => sub_eq_zero.mpr (h i).2
  intro L a u w
  let p : witnesses b := ⟨(L,u),a,w⟩
  exact ⟨sub_eq_zero.mp (LinearMap.congr_fun z p),sub_eq_zero.mp (LinearMap.congr_fun o p)⟩

end CatLib.Frobenius.Hodge.Weighted
